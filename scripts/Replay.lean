import Lean.CoreM
import Lean.Replay

/-!
Read the three object parts as in LeanChecker.replayFromImports. Load only
external modules as trusted imports. Replay project modules in dependency
order, passing the environment returned by the kernel to the next iteration.
The argument file comes from the local inventory of sources, not a glob of
objects. We check the ordering and closure again against the object headers.
-/

open Lean

def projectPart (n : Name) : IO ModuleData := do
  let base ← findOLean n
  let parts ← readModuleDataParts #[base, OLeanLevel.server.adjustFileName base,
    OLeanLevel.private.adjustFileName base]
  unless parts.size == 3 do throw <| IO.userError s!"Missing object parts for {n}"
  let some (data, _) := parts.back? | throw <| IO.userError s!"No data for {n}"
  return data

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one module list"
  initSearchPath (← findSysroot)
  let names ← IO.FS.lines path
  let mut imports : Array Import := #[]
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  let mut rows := #[]
  for line in names do
    let n := line.toName
    if n.getRoot != `CountingBounds || seen.contains n then
      throw <| IO.userError s!"Invalid local module {n}"
    let data ← projectPart n
    for i in data.imports do
      if i.module.getRoot == `CountingBounds then
        unless seen.contains i.module do
          throw <| IO.userError s!"Absent or out-of-order dependency {i.module} of {n}"
      else if !external.contains i.module then
        external := external.insert i.module
        imports := imports.push {module := i.module}
    seen := seen.insert n
    rows := rows.push (n, data)
  if rows.isEmpty then throw <| IO.userError "Empty replay"
  let (_, s) ← importModulesCore imports |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  if env.header.moduleNames.any (·.getRoot == `CountingBounds) then
    throw <| IO.userError "Unexpected local module in the initial environment"
  let mut current := env.toKernelEnv
  for (n, data) in rows do
    let mut cs := {}
    for ci in data.constants do
      cs := cs.insert ci.name ci
    unless cs.size == data.constants.size do
      throw <| IO.userError s!"Duplicate declaration in {n}"
    current ← current.replay cs
    for ci in data.constants do
      -- Lean.Replay omits compiler-only recursion helpers. Reject any other
      -- unsafe or partial constant. Their use in safe theorems
      -- would fail because the kernel has never received them.
      if ci.isPartial || ci.isUnsafe then
        unless ci.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected unsafe declaration {ci.name}"
        IO.println s!"compiler helper {ci.name}"
        continue
      let some c := current.find? ci.name | throw <| IO.userError s!"Missing {ci.name}"
      if c.type != ci.type || c.levelParams != ci.levelParams ||
         c.value? (allowOpaque := true) != ci.value? (allowOpaque := true) then
        throw <| IO.userError s!"Changed declaration {ci.name}"
    IO.println s!"replaying {n}"
    (← IO.getStdout).flush
