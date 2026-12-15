import Gdax.Chapter2.Integers

/-! # Chapter 3, §§1–2. Dedekind cuts of the positive rationals -/

namespace Gdax

namespace QPos

variable {N : Type} [Peano N] {x y : QPos N}

theorem irrefl (x : QPos N) : ¬ x < x := (theorem_81 x x).2.2.1 rfl

theorem total (x y : QPos N) : x ≤ y ∨ y ≤ x := by
  rcases (theorem_81 x y).1 with e | g | l
  · exact Or.inl (Or.inr e)
  · exact Or.inr (Or.inl g)
  · exact Or.inl (Or.inl l)

theorem not_lt (h : ¬x < y) : y ≤ x := by
  rcases (theorem_81 x y).1 with e | g | l
  · exact Or.inr e.symm
  · exact Or.inl g
  · exact False.elim (h l)

theorem add_right (h : x < y) (a : QPos N) : a + x < a + y := by
  rw [theorem_92 a x, theorem_92 a y]
  exact theorem_95 h a

theorem mul_right (h : x < y) (a : QPos N) : a * x < a * y := by
  rw [theorem_102 a x, theorem_102 a y]
  exact (theorem_105 x y a).2.2 h

theorem cancel_mul {a : QPos N} (h : a * x < a * y) : x < y := by
  rw [theorem_102 a x, theorem_102 a y] at h
  exact (theorem_106 _ _ _).2.2 h

instance : OfNat (QPos N) 1 := ⟨embed (Peano.one : N)⟩
theorem mul_one (x : QPos N) : x * 1 = x := (theorem_102 x 1).trans (one_mul x)
theorem div_mul (x y : QPos N) : x / y * y = x := (theorem_102 _ _).trans (mul_div x y)

instance : Std.Commutative (α := QPos N) (· * ·) := ⟨theorem_102⟩
instance : Std.Associative (α := QPos N) (· * ·) := ⟨theorem_103⟩
instance : Std.Commutative (α := QPos N) (· + ·) := ⟨theorem_92⟩
instance : Std.Associative (α := QPos N) (· + ·) := ⟨theorem_93⟩

end QPos

/-- Definition 28. A cut is determined by its lower class. -/
structure Cut (N : Type) [Peano N] where
  lower : QPos N → Prop
  inhabited : ∃ x, lower x
  proper : ∃ x, ¬ lower x
  down : ∀ {x y}, lower y → x < y → lower x
  raise : ∀ {x}, lower x → ∃ y, lower y ∧ x < y

namespace Cut
open QPos

variable {N : Type} [Peano N] {A B C : Cut N} {x y : QPos N}

/-- Definition 29. -/
@[ext] theorem ext (h : ∀ x, A.lower x ↔ B.lower x) : A = B := by
  cases A
  cases B
  exact congrArg_of_lower (funext fun x => propext (h x))
where
  congrArg_of_lower {a b : QPos N → Prop} {ha pa da ra hb pb db rb}
      (e : a = b) : (Cut.mk a ha pa da ra : Cut N) = Cut.mk b hb pb db rb := by
    cases e
    rfl

theorem theorem_116 (A : Cut N) : A = A := rfl
theorem theorem_117 (h : A = B) : B = A := h.symm
theorem theorem_118 (h : A = B) (k : B = C) : A = C := h.trans k
theorem theorem_119 (h : ¬A.lower x) (k : x < y) : ¬A.lower y := fun hy => h (A.down hy k)
theorem theorem_120 (h : A.lower x) (k : y < x) : A.lower y := A.down h k

theorem down_le (a : A.lower y) (h : x ≤ y) : A.lower x := by
  rcases h with h | rfl
  · exact A.down a h
  · exact a

theorem separate (a : A.lower x) (b : ¬ A.lower y) : x < y :=
  Classical.byContradiction fun h => b (down_le a (not_lt h))

/-- Definitions 30–31. A witness lies above the first cut and below the second. -/
instance : LT (Cut N) := ⟨fun A B => ∃ x, ¬ A.lower x ∧ B.lower x⟩

theorem theorem_121 (h : A > B) : B < A := h
theorem theorem_122 (h : A < B) : B > A := h

theorem subset (h : A < B) (ha : A.lower x) : B.lower x := by
  obtain ⟨y, na, b⟩ := h
  exact B.down b (separate ha na)

theorem irrefl (A : Cut N) : ¬ A < A := by
  rintro ⟨x, h, k⟩
  exact h k

theorem theorem_123 (A B : Cut N) : Peano.ExactlyOneOf (A = B) (A > B) (A < B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases g : A > B
    · exact .inr (.inl g)
    by_cases l : A < B
    · exact .inr (.inr l)
    left
    apply ext
    exact fun x => ⟨fun a => Classical.byContradiction fun b => g ⟨x, b, a⟩,
      fun b => Classical.byContradiction fun a => l ⟨x, a, b⟩⟩
  · rintro rfl; exact irrefl _
  · rintro rfl; exact irrefl _
  · rintro g ⟨x, a, b⟩
    exact a (subset g b)

/-- Definitions 32–33. -/
instance : LE (Cut N) := ⟨fun A B => A < B ∨ A = B⟩

theorem theorem_124 (h : A ≥ B) : B ≤ A := h
theorem theorem_125 (h : A ≤ B) : B ≥ A := h

theorem theorem_126 (h : A < B) (k : B < C) : A < C := by
  obtain ⟨x, a, b⟩ := h
  exact ⟨x, a, subset k b⟩

theorem theorem_127 (h : (A ≤ B ∧ B < C) ∨ (A < B ∧ B ≤ C)) : A < C := by
  rcases h with ⟨l | rfl, r⟩ | ⟨l, r | rfl⟩
  · exact theorem_126 l r
  · exact r
  · exact theorem_126 l r
  · exact l

theorem theorem_128 (h : A ≤ B) (k : B ≤ C) : A ≤ C := by
  rcases k with k | rfl
  · exact Or.inl (theorem_127 (.inl ⟨h, k⟩))
  · exact h

theorem total (A B : Cut N) : A ≤ B ∨ B ≤ A := by
  rcases (theorem_123 A B).1 with e | g | l
  · exact Or.inl (Or.inr e)
  · exact Or.inr (Or.inl g)
  · exact Or.inl (Or.inl l)

end Cut
end Gdax
