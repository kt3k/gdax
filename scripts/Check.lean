import Lean
import Gdax

/-! Run after lake build. Check each numbered proof against Lean's standard
axioms. The Peano data are parameters, so they add no global axioms. -/

open Lean

private def chapters : List (Name × Nat × Nat) :=
  [(`Gdax.Peano, 1, 36), (`Gdax.Fraction, 37, 77), (`Gdax.QPos, 78, 115),
   (`Gdax.Cut, 116, 162), (`Gdax.Real, 163, 205), (`Gdax.Complex, 206, 289)]

run_cmd do
  let env ← getEnv
  for (ns, first, last) in chapters do
    for i in [first:last + 1] do
      let decl := ns ++ Name.mkSimple s!"theorem_{i}"
      unless (env.find? decl).any (·.isTheorem) do
        throwError "Missing theorem: {decl}"
      for ax in ← collectAxioms decl do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} depends on unexpected axiom {ax}"
    logInfo m!"Checked {ns} theorems {first}–{last}"
