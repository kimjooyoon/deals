import Lean
import Sharp

/-! Fails unless each claim is proved by a theorem of exactly that statement, from the axioms of Lean itself alone, and if
a claim other than the one that shows why speaks of collisions that are only somewhere: such a claim says nothing. -/

open Lean Elab Command

def claims : List (Name × Name) := [
  (`Deals.sound, `Deals.Claims.Sound),
  (`Deals.complete, `Deals.Claims.Complete),
  (`Deals.small, `Deals.Claims.Small),
  (`Deals.oneState, `Deals.Claims.OneState),
  (`Deals.found, `Deals.Claims.Found),
  (`Deals.conserved, `Deals.Claims.Conserved),
  (`Deals.told, `Deals.Claims.Told),
  (`Deals.nothingLeftOut, `Deals.Claims.NothingLeftOut),
  (`Deals.waits, `Deals.Claims.Waits),
  (`Deals.somewhereSaysNothing, `Deals.Claims.SomewhereSaysNothing),
  (`Deals.bites, `Deals.Claims.Bites),
  (`Deals.real, `Deals.Claims.Real)]

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Whether this definition, or one of the ledger that it names, speaks of that. -/
partial def speaksOf (env : Environment) (what name : Name) (seen : NameSet := {}) : Bool × NameSet :=
  if name == what then (true, seen)
  else if seen.contains name || !(`Deals).isPrefixOf name then (false, seen)
  else match (env.find? name).bind (·.value?) with
    | some value => value.getUsedConstants.foldl (init := (false, seen.insert name)) fun (is, seen) used =>
      if is then (is, seen) else speaksOf env what used seen
    | none => (false, seen.insert name)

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
    unless (speaksOf env `Deals.Claims.Somewhere claim).1 == (claim == `Deals.Claims.SomewhereSaysNothing) do
      throwError "{claim} is about collisions that are only somewhere"
    let some (.thmInfo proof) := env.find? name | throwError "{name} isn't a theorem"
    unless proof.type == .const claim [] do throwError "{name} doesn't say {claim}"
    let axioms ← collectAxioms name
    for used in axioms do
      unless allowed.contains used do throwError "{name} rests on {used}"
    IO.println s!"{name} proves {claim} from {axioms.toList}"
