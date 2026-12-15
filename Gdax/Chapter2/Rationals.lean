import Gdax.Chapter2.Multiplication

/-! # Chapter 2, §5. Positive rational numbers

Equality of classes is equivalent to cross-multiplication. The lifts
of order, addition and multiplication use Theorems 45, 56 and 68.
-/

namespace Gdax
open Peano Fraction

/-- Definition 16. -/
def QPos (N : Type) [Peano N] := Quotient (inferInstance : Setoid (Fraction N))

namespace QPos

variable {N : Type} [Peano N] {X Y Z U : QPos N}

def ofFrac (x : Fraction N) : QPos N := Quotient.mk _ x

theorem rep (X : QPos N) : ∃ x, X = ofFrac x :=
  Quotient.inductionOn X fun x => ⟨x, rfl⟩

/-- Definition 17. -/
theorem eq_iff {x y : Fraction N} : ofFrac x = ofFrac y ↔ x ≈ y :=
  ⟨Quotient.exact, Quotient.sound⟩

theorem theorem_78 (X : QPos N) : X = X := rfl
theorem theorem_79 (h : X = Y) : Y = X := h.symm
theorem theorem_80 (h : X = Y) (k : Y = Z) : X = Z := h.trans k

/-- Definitions 18–19. -/
instance : LT (QPos N) where
  lt := Quotient.lift₂ (fun x y : Fraction N => x < y) fun _ _ _ _ h k =>
    propext ⟨fun l => theorem_45 l h k, fun l => theorem_45 l (theorem_38 h) (theorem_38 k)⟩

theorem lt_iff {x y : Fraction N} : ofFrac x < ofFrac y ↔ x < y := Iff.rfl

theorem theorem_81 (X Y : QPos N) : ExactlyOneOf (X = Y) (X > Y) (X < Y) := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  rw [eq_iff]
  exact theorem_41 x y

theorem theorem_82 (h : X > Y) : Y < X := h
theorem theorem_83 (h : X < Y) : Y > X := h

/-- Definitions 20–21. -/
instance : LE (QPos N) := ⟨fun X Y => X < Y ∨ X = Y⟩

theorem le_iff {x y : Fraction N} : ofFrac x ≤ ofFrac y ↔ x ≤ y := by
  change (ofFrac x < ofFrac y ∨ ofFrac x = ofFrac y) ↔ (x < y ∨ x ≈ y)
  rw [eq_iff, lt_iff]

theorem theorem_84 (h : X ≥ Y) : Y ≤ X := h
theorem theorem_85 (h : X ≤ Y) : Y ≥ X := h

theorem theorem_86 (h : X < Y) (k : Y < Z) : X < Z := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact lt_iff.mpr (theorem_50 (lt_iff.mp h) (lt_iff.mp k))

theorem theorem_87 (h : (X ≤ Y ∧ Y < Z) ∨ (X < Y ∧ Y ≤ Z)) : X < Z := by
  rcases h with ⟨l | rfl, r⟩ | ⟨l, r | rfl⟩
  · exact theorem_86 l r
  · exact r
  · exact theorem_86 l r
  · exact l

theorem theorem_88 (h : X ≤ Y) (k : Y ≤ Z) : X ≤ Z := by
  rcases k with k | rfl
  · exact Or.inl (theorem_87 (.inl ⟨h, k⟩))
  · exact h

theorem theorem_89 (X : QPos N) : ∃ Z, Z > X := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨z, h⟩ := theorem_53 x
  exact ⟨ofFrac z, h⟩

theorem theorem_90 (X : QPos N) : ∃ Z, Z < X := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨z, h⟩ := theorem_54 x
  exact ⟨ofFrac z, h⟩

theorem theorem_91 (h : X < Y) : ∃ Z, X < Z ∧ Z < Y := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, l, r⟩ := theorem_55 (lt_iff.mp h)
  exact ⟨ofFrac z, l, r⟩

/-- Definition 22. -/
noncomputable instance : Add (QPos N) where
  add := Quotient.lift₂ (fun x y : Fraction N => ofFrac (x + y))
    fun _ _ _ _ h k => eq_iff.mpr (theorem_56 h k)

theorem theorem_92 (X Y : QPos N) : X + Y = Y + X := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  exact eq_iff.mpr (theorem_58 x y)

theorem theorem_93 (X Y Z : QPos N) : X + Y + Z = X + (Y + Z) := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact eq_iff.mpr (theorem_59 x y z)

theorem theorem_94 (X Y : QPos N) : X + Y > X := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  exact theorem_60 x y

theorem theorem_95 (h : X > Y) (Z : QPos N) : X + Z > Y + Z := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact theorem_61 (lt_iff.mp h) z

def Compare (X Y A B : QPos N) : Prop :=
  (X > Y → A > B) ∧ (X = Y → A = B) ∧ (X < Y → A < B)

theorem theorem_96 (X Y Z : QPos N) : Compare X Y (X + Z) (Y + Z) :=
  ⟨fun h => theorem_95 h Z, fun h => congrArg (· + Z) h, fun h => theorem_95 h Z⟩

private theorem liftCompare {x y a b : Fraction N} (h : Fraction.Compare x y a b) :
    Compare (ofFrac x) (ofFrac y) (ofFrac a) (ofFrac b) :=
  ⟨h.1, fun e => eq_iff.mpr (h.2.1 (eq_iff.mp e)), h.2.2⟩

theorem theorem_97 (X Y Z : QPos N) : Compare (X + Z) (Y + Z) X Y := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact liftCompare (theorem_63 x y z)

theorem theorem_98 (h : X > Y) (k : Z > U) : X + Z > Y + U := by
  apply theorem_86 (theorem_95 h U)
  rw [theorem_92 X U, theorem_92 X Z]
  exact theorem_95 k X

theorem theorem_99 (h : (X > Y ∧ Z = U) ∨ (X = Y ∧ Z > U)) : X + Z > Y + U := by
  rcases h with ⟨p, rfl⟩ | ⟨rfl, q⟩
  · exact theorem_95 p _
  · rw [theorem_92 _ Z, theorem_92 _ U]
    exact theorem_95 q _

theorem theorem_100 (h : X ≥ Y) (k : Z ≥ U) : X + Z ≥ Y + U := by
  rcases h with h | rfl <;> rcases k with k | rfl
  · exact Or.inl (theorem_98 h k)
  · exact Or.inl (theorem_95 h _)
  · exact Or.inl (theorem_99 (.inr ⟨rfl, k⟩))
  · exact Or.inr rfl

theorem theorem_101 (h : X > Y) : UniqueSolution (fun U => Y + U = X) := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨u, hu, uniq⟩ := theorem_67 (lt_iff.mp h)
  refine ⟨ofFrac u, eq_iff.mpr hu, ?_⟩
  intro W hw
  obtain ⟨w, rfl⟩ := rep W
  exact eq_iff.mpr (uniq w (eq_iff.mp hw))

/-- Definition 23. Only positive differences are defined here. -/
noncomputable def difference (h : X > Y) : QPos N := Classical.choose (theorem_101 h)

theorem difference_spec (h : X > Y) : Y + difference h = X :=
  (Classical.choose_spec (theorem_101 h)).1

/-- Definition 24. -/
noncomputable instance : Mul (QPos N) where
  mul := Quotient.lift₂ (fun x y : Fraction N => ofFrac (x * y))
    fun _ _ _ _ h k => eq_iff.mpr (theorem_68 h k)

theorem theorem_102 (X Y : QPos N) : X * Y = Y * X := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  exact eq_iff.mpr (theorem_69 x y)

theorem theorem_103 (X Y Z : QPos N) : X * Y * Z = X * (Y * Z) := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact eq_iff.mpr (theorem_70 x y z)

theorem theorem_104 (X Y Z : QPos N) : X * (Y + Z) = X * Y + X * Z := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact eq_iff.mpr (theorem_71 x y z)

theorem theorem_105 (X Y Z : QPos N) : Compare X Y (X * Z) (Y * Z) := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact liftCompare (theorem_72 x y z)

theorem theorem_106 (X Y Z : QPos N) : Compare (X * Z) (Y * Z) X Y := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨z, rfl⟩ := rep Z
  exact liftCompare (theorem_73 x y z)

theorem theorem_107 (h : X > Y) (k : Z > U) : X * Z > Y * U := by
  apply theorem_86 ((theorem_105 X Y U).1 h)
  rw [theorem_102 X U, theorem_102 X Z]
  exact (theorem_105 Z U X).1 k

theorem theorem_108 (h : (X > Y ∧ Z = U) ∨ (X = Y ∧ Z > U)) : X * Z > Y * U := by
  rcases h with ⟨p, rfl⟩ | ⟨rfl, q⟩
  · exact (theorem_105 _ _ _).1 p
  · rw [theorem_102 _ Z, theorem_102 _ U]
    exact (theorem_105 _ _ _).1 q

theorem theorem_109 (h : X ≥ Y) (k : Z ≥ U) : X * Z ≥ Y * U := by
  rcases h with h | rfl <;> rcases k with k | rfl
  · exact Or.inl (theorem_107 h k)
  · exact Or.inl ((theorem_105 _ _ _).1 h)
  · exact Or.inl (theorem_108 (.inr ⟨rfl, k⟩))
  · exact Or.inr rfl

theorem theorem_110 (X Y : QPos N) : UniqueSolution (fun U => Y * U = X) := by
  obtain ⟨x, rfl⟩ := rep X
  obtain ⟨y, rfl⟩ := rep Y
  obtain ⟨u, hu, uniq⟩ := theorem_77 x y
  refine ⟨ofFrac u, eq_iff.mpr hu, ?_⟩
  intro W hw
  obtain ⟨w, rfl⟩ := rep W
  exact eq_iff.mpr (uniq w (eq_iff.mp hw))

end QPos
end Gdax
