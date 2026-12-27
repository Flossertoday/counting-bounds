import Lean
import CountingBounds

/-!
Extract real kernel constants from a non-module import, including private
proof bodies. We record direct type and value references separately. A
compiler-generated declaration may connect two source declarations.
-/
open Lean Meta Elab Command

namespace ProofInventory

def kind (c : ConstantInfo) := match c with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

def visibility : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

def refs (e : Expr) := (e.getUsedConstants.map toString).qsort (· < ·)

def render (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty 110

def binders (ty : Expr) : MetaM Json := forallTelescope ty fun xs conclusion => do
  let params ← xs.mapM fun x => do
    let b ← x.fvarId!.getDecl
    return Json.mkObj [("name",toJson b.userName.eraseMacroScopes.toString),
      ("binder", toJson (visibility b.binderInfo)), ("type",toJson (← render b.type)),
      ("proposition",toJson (← isProp b.type)), ("constants",toJson (refs b.type))]
  return Json.mkObj [("binders", toJson params), ("conclusion",toJson (← render conclusion))]

def describe (env : Environment) (modName : Name) (origins : Array String) (c : ConstantInfo) : MetaM Json := do
  let n := c.name
  let v := c.value? (allowOpaque := true)
  let r ← findDeclarationRanges? n
  let pos := (r.map (·.selectionRange.pos.line)).getD 0
  let last := (r.map (·.range.endPos.line)).getD 0
  let fields := if isStructure env n then getStructureFields env n else #[]
  let mut o := [("name",toJson n.toString),("module",toJson modName.toString),
    ("origins",toJson origins),("kind",toJson (kind c)),("line",toJson pos),("last",toJson last),
    ("private",toJson (isPrivateName n)),("display",toJson (privateToUserName n).toString),
    ("typeRefs",toJson (refs c.type)), ("termRefs",toJson ((v.map refs).getD #[])),
    ("hasBody",toJson v.isSome), ("typeHash",toJson (toString (hash c.type))),
    ("bodyHash",toJson ((v.map fun x => toString (hash x)).getD "")),
    ("fields",toJson (fields.map toString))]
  let axs ← collectAxioms n
  o := ("axioms",toJson (axs.map toString)) :: o
  if pos != 0 || !(privateToUserName n).isInternal then
    let ty ← render c.type
    let args ← binders c.type
    let exactTy ← withOptions (fun opts => ((opts.setBool `pp.all true).setBool
      `pp.notation false).setBool `pp.explicit true) (render c.type)
    o := ("explicitType",toJson exactTy) :: ("signature",toJson ty) :: ("args",args) :: o
  return Json.mkObj o

def inventory : MetaM Unit := do
  let env ← getEnv
  -- Lean lazily materializes equation theorems, possibly in several siblings.
  -- Compare the stored terms themselves before treating them as a single node.
  let mut owners : NameMap (Array String) := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot != `CountingBounds then continue
    for c in env.header.moduleData[i]!.constants do
      let names := (owners.find? c.name).getD #[]
      if names.contains m.toString then throwError "Repeated owner of {c.name}"
      owners := owners.insert c.name (names.push m.toString)
  let out ← IO.FS.Handle.mk "drafts/inventory.jsonl" .write
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if modName.getRoot != `CountingBounds then continue
    for info in env.header.moduleData[i]!.constants do
      let n := info.name
      let some c := env.find? n | throwError "Missing declaration {n}"
      let some origins := owners.find? n | throwError "Missing module for {n}"
      if origins.size > 1 then
        let r ← findDeclarationRanges? n
        if r.isSome || !c.isTheorem || !info.isTheorem || c.type != info.type ||
            c.levelParams != info.levelParams ||
            c.value? (allowOpaque := true) != info.value? (allowOpaque := true) then
          throwError "Conflicting declarations of {n} in {origins}"
      if seen.contains n then continue
      seen := seen.insert n
      let row ← describe env modName origins c
      out.putStrLn row.compress
  out.flush

end ProofInventory

set_option maxHeartbeats 0 in
set_option pp.proofs true in
set_option pp.funBinderTypes true in
set_option pp.piBinderTypes true in
set_option pp.maxSteps 200000 in
set_option pp.deepTerms true in
set_option pp.fullNames true in
run_cmd liftTermElabM do ProofInventory.inventory
