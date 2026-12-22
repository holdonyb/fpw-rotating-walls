import Review

/-! Emit a local catalogue. The construction and all acceptance files are
independent of this optional program. Run with the lean directory as cwd. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
set_option pp.proofs false in
set_option pp.maxSteps 100000 in
run_cmd do
  let env ← getEnv
  let lines := (← IO.FS.readFile "evidence/CheckPlanar.log").splitOn "\n"
  let names := (lines.filter (·.startsWith "MODULE ")).map
    (fun line => (line.drop 7).toString.trimAscii.toString.toName)
  let names : Std.HashSet Name := Std.HashSet.ofList (`FPW :: `Neutral :: `Match :: names)
  unless names.size == 475 do throwError "unexpected module count"
  let mut seen := 0
  let mut theorems := 0
  let mut ids : Std.HashMap Name Nat := {}
  let mut nextId := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains m do continue
    seen := seen + 1
    for ci in data.constants do
      if ci.isAxiom || ci.isUnsafe then throwError "unexpected declaration {ci.name}"
      if ci.isTheorem then theorems := theorems + 1
      if !ids.contains ci.name then ids := ids.insert ci.name nextId
      nextId := nextId + 1
  unless seen == 475 && theorems == 9337 do
    throwError "inventory mismatch {seen}, {theorems}"
  IO.FS.createDirAll "record"
  let out ← IO.FS.Handle.mk "record/decls.jsonl" .write
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains m do continue
    for ci in data.constants do
      let r ← findDeclarationRanges? ci.name
      let line := r.map (fun x => x.selectionRange.pos.line) |>.getD 0
      let mut deps : Array Nat := #[]
      for n in ci.getUsedConstantsAsSet do
        if let some i := ids[n]? then
          deps := deps.push i
      let ty ← liftTermElabM do
        let fmt ← Meta.ppExpr ci.type
        return fmt.pretty 116
      let obj := Json.mkObj [("id",toJson count),("module",toJson m.toString),
        ("name",toJson ci.name.toString), ("theorem",toJson ci.isTheorem),
        ("line",toJson line),("type",toJson ty),("uses",toJson (deps.qsort (· < ·)))]
      out.putStrLn obj.compress
      count := count + 1
  out.flush
  logInfo m!"INDEX modules={seen} declarations={count} unique_ids={ids.size} theorems={theorems}"
