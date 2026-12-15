import Gdax.Chapter2.Order

/-! # Chapter 2, §3. Addition of fractions -/

namespace Gdax.Fraction
open Peano

variable {N : Type} [Peano N] {x y z u : Fraction N}

/-- Definition 13. -/
noncomputable instance : Add (Fraction N) :=
  ⟨fun x y => ⟨x.num * y.den + y.num * x.den, x.den * y.den⟩⟩

theorem theorem_56 (h : x ≈ y) (k : z ≈ u) : x + z ≈ y + u := by
  change x.num * y.den = y.num * x.den at h
  change z.num * u.den = u.num * z.den at k
  change (x.num * z.den + z.num * x.den) * (y.den * u.den) =
    (y.num * u.den + u.num * y.den) * (x.den * z.den)
  rw [add_mul, add_mul]
  calc
    _ = x.num * y.den * (z.den * u.den) + z.num * u.den * (x.den * y.den) := by ac_rfl
    _ = _ := by rw [h, k]; ac_rfl

theorem theorem_57 (a b d : N) :
    (⟨a,d⟩ : Fraction N) + ⟨b,d⟩ ≈ (⟨a + b,d⟩ : Fraction N) := by
  change (a * d + b * d) * d = (a + b) * (d * d)
  rw [← add_mul, theorem_31]

theorem theorem_58 (x y : Fraction N) : x + y ≈ y + x := by
  change (x.num * y.den + y.num * x.den) * (y.den * x.den) =
    (y.num * x.den + x.num * y.den) * (x.den * y.den)
  ac_rfl

theorem theorem_59 (x y z : Fraction N) : (x + y) + z ≈ x + (y + z) := by
  change ((x.num * y.den + y.num * x.den) * z.den + z.num * (x.den * y.den)) *
    (x.den * (y.den * z.den)) = (x.num * (y.den * z.den) +
    (y.num * z.den + z.num * y.den) * x.den) * (x.den * y.den * z.den)
  rw [add_mul (x.num * y.den), add_mul (y.num * z.den)]
  ac_rfl

theorem theorem_60 (x y : Fraction N) : x + y > x := by
  change x.num * (x.den * y.den) < (x.num * y.den + y.num * x.den) * x.den
  rw [theorem_29 x.den y.den, ← theorem_31]
  exact mul_lt (theorem_18 _ _) _

theorem theorem_61 (h : x > y) (z : Fraction N) : x + z > y + z := by
  change y.num * x.den < x.num * y.den at h
  change (y.num * z.den + z.num * y.den) * (x.den * z.den) <
    (x.num * z.den + z.num * x.den) * (y.den * z.den)
  rw [add_mul, add_mul]
  have move (a b c : N) : a * b * (c * b) = a * c * (b * b) := by ac_rfl
  rw [move, move, show z.num * y.den * (x.den * z.den) =
    z.num * x.den * (y.den * z.den) by ac_rfl]
  exact add_lt (mul_lt h _) _

/-- The same comparison and cancellation arguments apply to both operations. -/
def Compare (x y a b : Fraction N) : Prop :=
  (x > y → a > b) ∧ (x ≈ y → a ≈ b) ∧ (x < y → a < b)

structure OrderedOp (op : Fraction N → Fraction N → Fraction N) : Prop where
  comm : ∀ x y, op x y ≈ op y x
  congr : ∀ {x y z u}, x ≈ y → z ≈ u → op x z ≈ op y u
  mono : ∀ {x y}, x > y → ∀ z, op x z > op y z

namespace OrderedOp
variable {op : Fraction N → Fraction N → Fraction N} (f : OrderedOp op)
include f

theorem preserve (x y z : Fraction N) : Compare x y (op x z) (op y z) :=
  ⟨fun h => f.mono h z, fun h => f.congr h (theorem_37 z), fun h => f.mono h z⟩

theorem cancel (x y z : Fraction N) : Compare (op x z) (op y z) x y := by
  have backward {a b : Fraction N} (h : op a z > op b z) : a > b := by
    rcases (theorem_41 a b).1 with e | g | l
    · exact False.elim ((theorem_41 _ _).2.1 (f.congr e (theorem_37 z)) h)
    · exact g
    · exact False.elim ((theorem_41 _ _).2.2.2 h (f.mono l z))
  refine ⟨backward, ?_, backward⟩
  intro e
  rcases (theorem_41 x y).1 with q | g | l
  · exact q
  · exact False.elim ((theorem_41 _ _).2.1 e (f.mono g z))
  · exact False.elim ((theorem_41 _ _).2.2.1 e (f.mono l z))

theorem both (h : x > y) (k : z > u) : op x z > op y u :=
  theorem_50 (f.mono h u) (theorem_44 (f.mono k x) (f.comm z x) (f.comm u x))

theorem mixed (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) : op x z > op y u := by
  rcases h with ⟨h | e, k⟩ | ⟨h, k | e⟩
  · exact f.both h k
  · exact theorem_44 (f.mono k x) (f.comm z x)
      (theorem_39 (f.comm u x) (f.congr (theorem_38 e) (theorem_37 u)))
  · exact f.both h k
  · exact theorem_44 (f.mono h z) (theorem_37 _) (f.congr (theorem_37 _) (theorem_38 e))

theorem weak (h : x ≥ y) (k : z ≥ u) : op x z ≥ op y u := by
  rcases h with h | e
  · exact Or.inl (f.mixed (.inr ⟨h, k⟩))
  rcases k with k | d
  · exact Or.inl (f.mixed (.inl ⟨Or.inr e, k⟩))
  · exact Or.inr (f.congr e d)

theorem unique (h : op y u ≈ x) (k : op y z ≈ x) : u ≈ z :=
  (f.cancel u z y).2.1 (theorem_39 (f.comm u y)
    (theorem_39 h (theorem_39 (theorem_38 k) (f.comm y z))))

end OrderedOp

private theorem sumOp : OrderedOp (N := N) (· + ·) :=
  ⟨theorem_58, theorem_56, theorem_61⟩

theorem theorem_62 (x y z : Fraction N) : Compare x y (x + z) (y + z) :=
  sumOp.preserve x y z

theorem theorem_63 (x y z : Fraction N) : Compare (x + z) (y + z) x y :=
  sumOp.cancel x y z

theorem theorem_64 (h : x > y) (k : z > u) : x + z > y + u := sumOp.both h k

theorem theorem_65 (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) : x + z > y + u :=
  sumOp.mixed h

theorem theorem_66 (h : x ≥ y) (k : z ≥ u) : x + z ≥ y + u := sumOp.weak h k

/-- Definition 14. The proof of strict inequality supplies the positive numerator. -/
noncomputable def difference (h : x > y) : Fraction N :=
  ⟨Classical.choose (show ∃ a, x.num * y.den = y.num * x.den + a from h), x.den * y.den⟩

theorem difference_spec (h : x > y) : y + difference h ≈ x := by
  let a := (difference h).num
  have ha : x.num * y.den = y.num * x.den + a :=
    Classical.choose_spec (show ∃ a, x.num * y.den = y.num * x.den + a from h)
  change (y.num * (x.den * y.den) + a * y.den) * x.den =
    x.num * (y.den * (x.den * y.den))
  rw [← theorem_31 y.num, ← add_mul, ← ha]
  ac_rfl

theorem theorem_67 (h : x > y) :
    ∃ u, y + u ≈ x ∧ ∀ w, y + w ≈ x → w ≈ u :=
  ⟨difference h, difference_spec h, fun _ hw => sumOp.unique hw (difference_spec h)⟩

end Gdax.Fraction
