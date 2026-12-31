module

public meta import Lean.Elab.Command
public meta import Lean.Util.FoldConsts

@[expose] public meta section

/-! Replace the sequence of levels only where the original proof applies unchanged.
Submit each complete type and proof again to the Lean kernel. The substitutions are
listed at each call, with no copied inductives or new assumptions. -/
set_option autoImplicit false
namespace IIR.Replay
open Lean Elab Command

def replace (ρ : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
  | .const n us => (ρ.find? n).map (fun m => Expr.const m us)
  | _ => none

def copy (ρ : NameMap Name) (n m : Name) : CoreM Unit := do
  let info ← getConstInfo n
  let convert := replace ρ
  let type := convert info.type
  match info with
  | .thmInfo h =>
    addDecl (.thmDecl { name := m, levelParams := h.levelParams, type := type,
                        value := convert h.value })
  | .defnInfo h =>
    addDecl (.defnDecl { name := m, levelParams := h.levelParams, type := type,
                         value := convert h.value, hints := h.hints, safety := .safe }) (forceExpose := true)
  | _ => throwError "Expected an ordinary theorem or definition, got {n}"

def perform (existing fresh : List (Name × Name)) : CoreM Unit := do
  let mut ρ := ({} : NameMap Name)
  for (n,m) in existing do
    let _ ← getConstInfo m
    ρ := ρ.insert n m
  for (n,m) in fresh do
    copy ρ n m
    ρ := ρ.insert n m

syntax "recheck_declarations" "[" (ident " => " ident),* "]" "[" (ident " => " ident),* "]" : command

elab_rules : command
  | `(recheck_declarations [ $[$u:ident => $v:ident],* ] [ $[$x:ident => $y:ident],* ]) => do
    let entries (a b : Array Ident) :=
      (a.toList.map (fun z => z.getId)).zip (b.toList.map (fun z => z.getId))
    liftCoreM <| perform (entries u v) (entries x y)

end IIR.Replay
