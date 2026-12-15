import Gdax.Chapter2.Addition

/-! # Chapter 2, §4. Multiplication of fractions -/

namespace Gdax.Fraction
open Peano

variable {N : Type} [Peano N] {x y z u : Fraction N}

/-- Definition 15. -/
noncomputable instance : Mul (Fraction N) :=
  ⟨fun x y => ⟨x.num * y.num, x.den * y.den⟩⟩

theorem theorem_68 (h : x ≈ y) (k : z ≈ u) : x * z ≈ y * u := by
  change x.num * y.den = y.num * x.den at h
  change z.num * u.den = u.num * z.den at k
  change x.num * z.num * (y.den * u.den) = y.num * u.num * (x.den * z.den)
  calc
    _ = x.num * y.den * (z.num * u.den) := by ac_rfl
    _ = _ := by rw [h, k]; ac_rfl

theorem theorem_69 (x y : Fraction N) : x * y ≈ y * x := by
  change x.num * y.num * (y.den * x.den) = y.num * x.num * (x.den * y.den)
  ac_rfl

theorem theorem_70 (x y z : Fraction N) : (x * y) * z ≈ x * (y * z) := by
  change x.num * y.num * z.num * (x.den * (y.den * z.den)) =
    x.num * (y.num * z.num) * (x.den * y.den * z.den)
  ac_rfl

theorem theorem_71 (x y z : Fraction N) : x * (y + z) ≈ x * y + x * z := by
  change x.num * (y.num * z.den + z.num * y.den) * (x.den * y.den * (x.den * z.den)) =
    (x.num * y.num * (x.den * z.den) + x.num * z.num * (x.den * y.den)) *
    (x.den * (y.den * z.den))
  rw [theorem_30, add_mul, add_mul]
  ac_rfl

private theorem productOp : OrderedOp (N := N) (· * ·) := by
  refine ⟨theorem_69, theorem_68, ?_⟩
  intro x y h z
  change y.num * x.den < x.num * y.den at h
  change y.num * z.num * (x.den * z.den) < x.num * z.num * (y.den * z.den)
  have move (a b : N) : a * z.num * (b * z.den) = a * b * (z.num * z.den) := by ac_rfl
  rw [move, move]
  exact mul_lt h _

theorem theorem_72 (x y z : Fraction N) : Compare x y (x * z) (y * z) :=
  productOp.preserve x y z

theorem theorem_73 (x y z : Fraction N) : Compare (x * z) (y * z) x y :=
  productOp.cancel x y z

theorem theorem_74 (h : x > y) (k : z > u) : x * z > y * u := productOp.both h k

theorem theorem_75 (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) : x * z > y * u :=
  productOp.mixed h

theorem theorem_76 (h : x ≥ y) (k : z ≥ u) : x * z ≥ y * u := productOp.weak h k

theorem theorem_77 (x y : Fraction N) :
    ∃ u, y * u ≈ x ∧ ∀ w, y * w ≈ x → w ≈ u := by
  let v : Fraction N := ⟨x.num * y.den, x.den * y.num⟩
  have hv : y * v ≈ x := by
    change y.num * (x.num * y.den) * x.den = x.num * (y.den * (x.den * y.num))
    ac_rfl
  exact ⟨v, hv, fun _ hw => productOp.unique hw hv⟩

end Gdax.Fraction
