import Gdax.Chapter2.Equivalence

/-! # Chapter 2, §2. Order on fractions -/

namespace Gdax.Fraction
open Peano

variable {N : Type} [Peano N] {x y z u : Fraction N}

/-- Definitions 9–10. -/
instance : LT (Fraction N) := ⟨fun x y => x.num * y.den < y.num * x.den⟩

theorem theorem_41 (x y : Fraction N) : ExactlyOneOf (x ≈ y) (x > y) (x < y) :=
  theorem_10 (x.num * y.den) (y.num * x.den)

theorem theorem_42 (h : x > y) : y < x := h
theorem theorem_43 (h : x < y) : y > x := h

/-- Definitions 11–12. Weak comparison uses equivalence, not pair equality. -/
instance : LE (Fraction N) := ⟨fun x y => x < y ∨ x ≈ y⟩

-- Clear all three denominators so that the middle terms coincide.
private theorem chain (h : (x ≤ y ∧ y < z) ∨ (x < y ∧ y ≤ z)) : x < z := by
  let a := x.num * y.den * z.den
  let b := y.num * x.den * z.den
  let c := z.num * x.den * y.den
  have xy : Compare (x.num * y.den) (y.num * x.den) a b := theorem_32 _ _ _
  have yz : Compare (y.num * z.den) (z.num * y.den) b c := by
    unfold b c
    rw [show y.num * x.den * z.den = y.num * z.den * x.den by ac_rfl,
        show z.num * x.den * y.den = z.num * y.den * x.den by ac_rfl]
    exact theorem_32 _ _ _
  have ac : a < c := by
    rcases h with ⟨l | e, r⟩ | ⟨l, r | e⟩
    · exact theorem_15 (xy.2.2 l) (yz.2.2 r)
    · exact theorem_16 (.inl ⟨Or.inr (xy.2.1 e), yz.2.2 r⟩)
    · exact theorem_15 (xy.2.2 l) (yz.2.2 r)
    · exact theorem_16 (.inr ⟨xy.2.2 l, Or.inr (yz.2.1 e)⟩)
  apply (theorem_33 (x.num * z.den) (z.num * x.den) y.den).2.2
  rw [show x.num * z.den * y.den = a by unfold a; ac_rfl]
  exact ac

theorem theorem_45 (h : x < y) (p : x ≈ z) (q : y ≈ u) : z < u :=
  chain (.inr ⟨chain (.inl ⟨Or.inr (theorem_38 p), h⟩), Or.inr q⟩)

theorem theorem_44 (h : x > y) (p : x ≈ z) (q : y ≈ u) : z > u :=
  theorem_45 h q p

theorem theorem_47 (h : x ≤ y) (p : x ≈ z) (q : y ≈ u) : z ≤ u :=
  Or.imp (fun l => theorem_45 l p q)
    (fun e => theorem_39 (theorem_38 p) (theorem_39 e q)) h

theorem theorem_46 (h : x ≥ y) (p : x ≈ z) (q : y ≈ u) : z ≥ u :=
  theorem_47 h q p

theorem theorem_48 (h : x ≥ y) : y ≤ x := h
theorem theorem_49 (h : x ≤ y) : y ≥ x := h

theorem theorem_50 (h : x < y) (k : y < z) : x < z :=
  chain (.inl ⟨Or.inl h, k⟩)

theorem theorem_51 (h : (x ≤ y ∧ y < z) ∨ (x < y ∧ y ≤ z)) : x < z := chain h

theorem theorem_52 (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  rcases k with l | e
  · exact Or.inl (chain (.inl ⟨h, l⟩))
  · exact theorem_47 h (theorem_37 _) e

theorem theorem_53 (x : Fraction N) : ∃ z, z > x :=
  ⟨⟨x.num + 1, x.den⟩, mul_lt (theorem_18 x.num 1) x.den⟩

theorem theorem_54 (x : Fraction N) : ∃ z, z < x := by
  refine ⟨⟨x.num, x.den + 1⟩, ?_⟩
  change x.num * x.den < x.num * (x.den + 1)
  rw [theorem_30]
  exact theorem_18 _ _

/-- The mediant lies strictly between the two fractions. -/
theorem theorem_55 (h : x < y) : ∃ z, x < z ∧ z < y := by
  change x.num * y.den < y.num * x.den at h
  refine ⟨⟨x.num + y.num, x.den + y.den⟩, ?_, ?_⟩
  · change x.num * (x.den + y.den) < (x.num + y.num) * x.den
    rw [theorem_30, add_mul, theorem_6, theorem_6 (x.num * x.den)]
    exact add_lt h _
  · change (x.num + y.num) * y.den < y.num * (x.den + y.den)
    rw [add_mul, theorem_30]
    exact add_lt h _

end Gdax.Fraction
