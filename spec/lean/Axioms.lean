import Lean
import Proofs

/-! Fails unless each claim is proved by a theorem of exactly that statement, from the axioms of Lean itself alone. -/

open Lean Elab Command

def claims : List (Name × Name) := [
  (`Deals.sound, `Deals.Claims.Sound),
  (`Deals.complete, `Deals.Claims.Complete),
  (`Deals.oneState, `Deals.Claims.OneState),
  (`Deals.conserved, `Deals.Claims.Conserved),
  (`Deals.told, `Deals.Claims.Told),
  (`Deals.nothingLeftOut, `Deals.Claims.NothingLeftOut),
  (`Deals.waits, `Deals.Claims.Waits)]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

run_cmd do
  let env ← getEnv
  -- What the file of the claims says is claimed, and what is proved, are the same.
  let some file := env.getModuleIdx? `Claims | throwError "there is no file of claims"
  let isClaim (name : Name) (info : ConstantInfo) :=
    env.getModuleIdxFor? name == some file && info.type == .sort .zero && !name.isInternal
  let written := env.constants.map₁.fold (fun all name info => if isClaim name info then name :: all else all) []
  for name in written do
    unless claims.any (·.2 == name) do throwError "{name} is claimed, and nothing proves it"
  for (name, claim) in claims do
    unless written.contains claim do throwError "{claim} isn't in the file of the claims"
    let some (.thmInfo proof) := env.find? name | throwError "{name} isn't a theorem"
    unless proof.type == .const claim [] do throwError "{name} doesn't say {claim}"
    let axioms ← collectAxioms name
    for used in axioms do
      unless allowed.contains used do throwError "{name} rests on {used}"
    IO.println s!"{name} proves {claim} from {axioms.toList}"
