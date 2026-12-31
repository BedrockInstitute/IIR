module
import all LeanExport.Parse

import all Lake.Check.Compare
import all Lake.Check.Axioms
import Lean.Data.Json

open Lean

/- Read files as exported by Lean's own command-line tools. The roots and
axioms come from the registration file. Include the primitive constants used
in the comparison by Lake in toolchain 4.36.0. -/
private def primitive : Array Name := #[
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq,
  ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char,
  ``optParam, ``autoParam, ``semiOutParam, ``outParam
]

private def readExport (file : String) : IO LeanExport.ExportedEnv := do
  LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk file .read)

private def names (data : Json) (key : String) : IO (Array Name) := do
  let entries ← IO.ofExcept <| data.getObjValAs? (Array String) key
  return entries.map String.toName

public def main (args : List String) : IO Unit := do
  let data ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  let ts ← names data "theorem_names"
  let ds ← names data "definition_names"
  let as ← names data "permitted_axioms"
  let targets := ts ++ as
  match args with
  | [] =>
    let roots := #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind] ++ targets ++ primitive ++ ds
    for root in roots do
      IO.println root
  | [a,b] =>
    let ch ← readExport a
    let sol ← readExport b
    IO.println s!"Parsed {ch.constOrder.size} challenge and {sol.constOrder.size} solution constants."
    IO.ofExcept <| Lake.Check.compareAt ch sol targets ds primitive
    IO.println s!"Matched {ts.size} theorem and {ds.size} definition targets."
    IO.ofExcept <| Lake.Check.checkAxioms sol ts ds as
    IO.println "Axiom check passed."
  | _ => throw <| IO.userError "Supply no files to obtain roots or two Lean NDJSON exports to check."
