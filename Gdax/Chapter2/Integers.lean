import Gdax.Chapter2.Rationals

/-! # Chapter 2, §5. Positive integers and the Archimedean property -/

namespace Gdax
open Peano

variable {N : Type} [Peano N]

/-- Transport the five axioms along a bijection. This argument also applies
to the copies of the natural numbers in Chapters 3 and 5. -/
theorem peanoImage {A : Type} (f : N → A)
    (inj : ∀ {x y}, f x = f y → x = y) (surj : ∀ a, ∃ x, f x = a) :
    ∃ p : Peano A, p.one = f 1 ∧ ∀ x, p.succ (f x) = f (succ x) := by
  let g := fun a => Classical.choose (surj a)
  have fg (a) : f (g a) = a := Classical.choose_spec (surj a)
  have gf (x) : g (f x) = x := inj (fg (f x))
  let s := fun a => f (succ (g a))
  have step (x) : s (f x) = f (succ x) := by unfold s; rw [gf]
  refine ⟨⟨f 1, s, ?_, ?_, ?_⟩, rfl, step⟩
  · exact fun a e => succ_ne_one (g a) (inj e)
  · intro a b e
    have h : g a = g b := succ_injective (inj e)
    exact (fg a).symm.trans ((congrArg f h).trans (fg b))
  · intro P base next a
    obtain ⟨x, rfl⟩ := surj a
    apply induct (fun y => P (f y))
    · exact base
    · intro y ih
      rw [← step]
      exact next _ ih

namespace QPos

/-- Definition 26. The class of the fraction x/1. -/
def embed (x : N) : QPos N := ofFrac ⟨x, 1⟩

theorem theorem_111 (x y : N) :
    (embed x > embed y ↔ x > y) ∧ (embed x = embed y ↔ x = y) ∧
    (embed x < embed y ↔ x < y) := by
  unfold embed
  rw [eq_iff]
  change (x * 1 > y * 1 ↔ x > y) ∧ (x * 1 = y * 1 ↔ x = y) ∧ (x * 1 < y * 1 ↔ x < y)
  rw [mul_one, mul_one]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Definition 25. -/
def Integral (X : QPos N) : Prop := ∃ x : N, embed x = X

theorem theorem_112 (x y : N) :
    embed x + embed y = embed (x + y) ∧ embed x * embed y = embed (x * y) := by
  refine ⟨eq_iff.mpr (Fraction.theorem_57 x y 1), ?_⟩
  change ofFrac (⟨x * y, (1 : N) * 1⟩ : Fraction N) = ofFrac ⟨x * y, 1⟩
  rw [mul_one]

def integer (x : N) : {X : QPos N // Integral X} := ⟨embed x, x, rfl⟩

theorem theorem_113 :
    ∃ p : Peano {X : QPos N // Integral X},
      p.one = integer (1 : N) ∧ ∀ x : N, p.succ (integer x) = integer (succ x) := by
  apply peanoImage integer
  · exact fun {x y} e => (theorem_111 x y).2.1.mp (congrArg Subtype.val e)
  · intro a
    obtain ⟨x, hx⟩ := a.property
    exact ⟨x, Subtype.ext hx⟩

theorem theorem_114 (x y : N) : embed y * ofFrac ⟨x, y⟩ = embed x := by
  change ofFrac (⟨y * x, 1 * y⟩ : Fraction N) = ofFrac ⟨x, 1⟩
  apply eq_iff.mpr
  change y * x * 1 = x * (1 * y)
  rw [mul_one, one_mul, theorem_29]

/-- Definition 27. -/
noncomputable instance : Div (QPos N) := ⟨fun X Y => Classical.choose (theorem_110 X Y)⟩

theorem mul_div (X Y : QPos N) : Y * (X / Y) = X :=
  (Classical.choose_spec (theorem_110 X Y)).1

theorem one_mul (X : QPos N) : embed (1 : N) * X = X := by
  obtain ⟨x, rfl⟩ := rep X
  change ofFrac (⟨1 * x.num, 1 * x.den⟩ : Fraction N) = ofFrac x
  rw [Peano.one_mul, Peano.one_mul]

/-- A fraction is bounded above by its numerator. -/
theorem num_bound (x y : N) : ofFrac ⟨x, y⟩ ≤ embed x := by
  rw [← theorem_114 x y]
  have one_le : embed (1 : N) ≤ embed y :=
    Or.imp (theorem_111 1 y).2.2.mpr (theorem_111 1 y).2.1.mpr (theorem_24 y)
  have h := theorem_109 one_le (show ofFrac ⟨x, y⟩ ≥ ofFrac ⟨x, y⟩ from Or.inr rfl)
  rw [one_mul] at h
  exact h

theorem theorem_115 (X Y : QPos N) : ∃ z : N, embed z * X > Y := by
  obtain ⟨Z, hz⟩ := theorem_89 (Y / X)
  obtain ⟨⟨z, v⟩, rfl⟩ := rep Z
  have lt := theorem_87 (.inr ⟨hz, num_bound z v⟩)
  have h := (theorem_105 (Y / X) (embed z) X).2.2 lt
  rw [theorem_102 (Y / X), mul_div] at h
  exact ⟨z, h⟩

end QPos
end Gdax
