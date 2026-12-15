/-! # Chapter 1, §1. The five Peano axioms

The carrier is an arbitrary type. Its first element is one.
The types of the first two fields express Axioms 1 and 2, including
the fact that the successor is a total, single-valued operation.
-/

namespace Gdax

class Peano (N : Type) where
  one : N
  succ : N → N
  succ_ne_one : ∀ x, succ x ≠ one
  succ_injective : ∀ {x y}, succ x = succ y → x = y
  induction : ∀ P : N → Prop, P one → (∀ x, P x → P (succ x)) → ∀ x, P x

namespace Peano

variable {N : Type} [Peano N]

scoped instance : OfNat N 1 := ⟨one⟩

theorem induct (P : N → Prop) (base : P 1) (step : ∀ x, P x → P (succ x)) :
    ∀ x, P x := induction P base step

theorem theorem_1 {x y : N} (h : x ≠ y) : succ x ≠ succ y :=
  fun e => h (succ_injective e)

theorem theorem_2 (x : N) : succ x ≠ x :=
  induction (fun y => succ y ≠ y) (succ_ne_one (1 : N))
    (fun _ ih => theorem_1 ih) x

/-- Existence and uniqueness, without a dependency on Mathlib. -/
def UniqueSolution {α : Type} (P : α → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

theorem theorem_3 (x : N) (h : x ≠ 1) :
    UniqueSolution (fun u => x = succ u) := by
  revert h
  apply induction (fun y => y ≠ 1 → UniqueSolution (fun u => y = succ u))
  · exact fun h => False.elim (h rfl)
  · exact fun y _ _ => ⟨y, rfl, fun _ e => succ_injective e.symm⟩

end Peano
end Gdax
