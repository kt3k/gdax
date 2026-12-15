import Gdax.Chapter1.Multiplication

/-! # Chapter 2, §1. Fractions and equivalence -/

namespace Gdax

open Peano

variable {N : Type} [Peano N]

-- Use the laws just proved in Chapter 1 for associative-commutative rewriting.
namespace Peano
scoped instance : Std.Commutative (α := N) (· * ·) := ⟨theorem_29⟩
scoped instance : Std.Associative (α := N) (· * ·) := ⟨theorem_31⟩
scoped instance : Std.Commutative (α := N) (· + ·) := ⟨theorem_6⟩
scoped instance : Std.Associative (α := N) (· + ·) := ⟨theorem_5⟩
end Peano

/-- Definition 7. Both components are positive by construction. -/
structure Fraction (N : Type) where
  num : N
  den : N

namespace Fraction

/-- Definition 8. -/
def equiv (x y : Fraction N) : Prop := x.num * y.den = y.num * x.den

variable {x y z u : Fraction N}

theorem theorem_37 (x : Fraction N) : equiv x x := rfl

theorem theorem_38 (h : equiv x y) : equiv y x := Eq.symm h

theorem theorem_39 (h : equiv x y) (k : equiv y z) : equiv x z := by
  unfold equiv at *
  apply (theorem_33 _ _ y.den).2.1
  calc
    _ = x.num * y.den * z.den := by ac_rfl
    _ = y.num * x.den * z.den := by rw [h]
    _ = y.num * z.den * x.den := by ac_rfl
    _ = z.num * y.den * x.den := by rw [k]
    _ = _ := by ac_rfl

instance : Setoid (Fraction N) where
  r := equiv
  iseqv := ⟨theorem_37, theorem_38, theorem_39⟩

theorem theorem_40 (x : Fraction N) (a : N) : x ≈ (⟨x.num * a, x.den * a⟩ : Fraction N) := by
  change x.num * (x.den * a) = x.num * a * x.den
  ac_rfl

end Fraction
end Gdax
