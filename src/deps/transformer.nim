import plugins
import std/[os, osproc, strutils, syncio]
import ./[collect, errors, ir, proofgen, proofmodel, semantic]

type ProofJob = object
  name: string
  path: string
  source: LineInfo

const NtlaPragmas = ["tlaAction", "tlaInit", "tlaSpec", "tlaCheck", "tlaAssume", "tlaStrictVerify"]

proc isNtlaPragma(n: NifCursor): bool =
  if n.kind in {Symbol, SymbolDef, Ident}:
    let name = if n.kind == Ident: n.identText else: n.symText
    return name.split('.')[0] in NtlaPragmas
  if n.kind != TagLit: return false
  if n.tagText == "pragma":
    let name = firstChild(n)
    let text = if name.kind == Ident: name.identText else: name.symText
    return text.split('.')[0] in NtlaPragmas
  if n.otherKind == KvU:
    let name = firstChild(n)
    let text = if name.kind == Ident: name.identText else: name.symText
    return text.split('.')[0] in NtlaPragmas
  false

proc copyWithoutNtlaPragmas(outTree: var NifBuilder; input: var NifCursor) =
  ## Only inspect pragma entries inside their pragma list; a user symbol with the
  ## same spelling elsewhere in the module must never be removed.
  if not input.hasMore: return
  if input.kind == TagLit and input.isNtlaPragma and
      (input.tagText == "pragma" or input.otherKind == KvU):
    input.skip()
    return
  if input.kind == TagLit and input.otherKind == PragmasU:
    outTree.copyInto(input):
      while input.hasMore:
        if input.isNtlaPragma: input.skip()
        else: copyWithoutNtlaPragmas(outTree, input)
    return
  if input.kind != TagLit:
    outTree.takeTree(input)
    return
  outTree.copyInto(input):
    while input.hasMore:
      copyWithoutNtlaPragmas(outTree, input)

proc prepareProofJobs(module: NifCursor; collected: CollectedModule;
                      jobs: var seq[ProofJob]) =
  ## Lower and write one isolated tlanif module per proof function. No proof
  ## means no job, and normal Nim compilation can proceed independently.
  for index, raw in collected.proofs:
    let lowered = lowerProof(raw, collected.cache)
    if hasErrors(): continue
    if lowered.init.kind == tnInvalid: continue
    try:
      var tree = generateProof(lowered)
      let path = getTempDir() / ("ntla-" & raw.name & "-" & $index & ".nif")
      writeFile(path, renderTree(tree))
      jobs.add ProofJob(name: raw.name, path: path, source: raw.function.info)
    except:
      reportError(raw.function.info, "failed to write the generated proof NIF")

proc launchProofJobs(jobs: seq[ProofJob]; module: NifCursor; strictVerify: bool) =
  ## Strict mode joins all checker processes and forwards their output. Regular
  ## mode returns immediately after starting one result file per proof.
  if jobs.len == 0: return
  try:
    if strictVerify:
      ## Start every checker before waiting so independent functions explore at
      ## the same time, then surface each exit status in the compiler run.
      var processes: seq[(Process, ProofJob)] = @[]
      for job in jobs:
        try:
          stdout.writeLine "tlanif proof `" & job.name & "`: starting"
          flushFile(stdout)
          processes.add (startProcess("tlanif", args = @[job.path],
            options = {poUsePath, poParentStreams}), job)
        except:
          reportError(job.source, "could not start tlanif for proof `" & job.name & "`")
      for (process, job) in processes:
        let exitCode = waitForExit(process)
        close(process)
        if exitCode != 0:
          stdout.writeLine "tlanif proof `" & job.name & "`: failed (exit " & $exitCode & ")"
          reportError(job.source, "tlanif failed for proof `" & job.name &
            "` with exit code " & $exitCode)
        else:
          stdout.writeLine "tlanif proof `" & job.name & "`: passed"
    else:
      ## Give each background checker an isolated result file. Proofs can finish
      ## in any order without overwriting one another or delaying compilation.
      let resultDir = getCurrentDir() / "proof_result"
      let createResultDir = execCmdEx("mkdir -p " & quoteShell(resultDir))
      if createResultDir[1] != 0:
        reportNodeError(module, "could not create proof_result directory: " & createResultDir[0])
        return
      for index, job in jobs:
        let resultFile = resultDir / (job.name & "-" & $index & ".txt")
        let launch = execCmdEx("tlanif " & quoteShell(job.path) & " > " &
          quoteShell(resultFile) & " 2>&1 &")
        if launch[1] != 0:
          reportError(job.source, "could not start background tlanif proof `" & job.name &
            "`: " & launch[0])
  except:
    reportNodeError(module, "could not launch the generated tlanif proofs")

proc transform(module: NifCursor): NifBuilder =
  ## Normalize the whole module once. Collection, overload resolution and
  ## lowering consume this CIR from this point forward.
  let moduleIR = toIR(module)
  stdout.writeLine("NTLA CIR:\n" & renderIR(moduleIR))
  let collected = collectModule(moduleIR, module)
  result = createTree()
  result.openTree("stmts", module.info)
  if hasErrors():
    appendErrors(result)
    result.closeTree()
    return
  if collected.proofs.len == 0:
    result.closeTree()
    result = createTree()
    var input = module
    copyWithoutNtlaPragmas(result, input)
    return

  var jobs: seq[ProofJob] = @[]
  try:
    prepareProofJobs(module, collected, jobs)
  except:
    reportNodeError(module, "failed to collect, lower, or write the generated proof module")
  if hasErrors():
    appendErrors(result)
    result.closeTree()
    return

  launchProofJobs(jobs, module, collected.strictVerify)
  if hasErrors():
    appendErrors(result)
    result.closeTree()
    return

  result.closeTree()
  result = createTree()
  var input = module
  copyWithoutNtlaPragmas(result, input)

saveTree transform(loadPluginInput())
