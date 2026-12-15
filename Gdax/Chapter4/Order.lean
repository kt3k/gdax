import Gdax.Chapter3.SquareRoots

/-! # Chapter 4, §§1–2. Signed real numbers -/

namespace Gdax

/-- Definition 43. Every cut is strictly positive. -/
inductive Real (N : Type) [Peano N] where
  | pos (a : Cut N)
  | zero
  | neg (a : Cut N)

namespace Real
open Cut

variable {N : Type} [Peano N] {x y z : Real N}

instance : OfNat (Real N) 0 := ⟨zero⟩
instance : OfNat (Real N) 1 := ⟨pos 1⟩

theorem theorem_163 (x : Real N) : x = x := rfl
theorem theorem_164 (h : x = y) : y = x := h.symm
theorem theorem_165 (h : x = y) (k : y = z) : x = z := h.trans k

/-- Definition 44. -/
def abs : Real N → Real N
  | pos a | neg a => pos a
  | zero => zero

theorem theorem_166 (h : x ≠ 0) : ∃ a, abs x = pos a := by
  cases x with
  | pos a | neg a => exact ⟨a, rfl⟩
  | zero => exact False.elim (h rfl)

/-- Definitions 45–46. -/
def lt : Real N → Real N → Prop
  | pos a, pos b => a < b
  | neg a, neg b => b < a
  | neg _, zero | neg _, pos _ | zero, pos _ => True
  | _, _ => False

instance : LT (Real N) := ⟨lt⟩

private theorem order_cases (x y : Real N) : x = y ∨ x > y ∨ x < y := by
  cases x <;> cases y <;> change _ = _ ∨ lt _ _ ∨ lt _ _ <;> simp [lt]
  · exact (theorem_123 _ _).1
  · rename_i a b
    rcases (theorem_123 a b).1 with e | g | l
    · exact .inl e
    · exact .inr (.inr g)
    · exact .inr (.inl l)

theorem irrefl (x : Real N) : ¬ x < x := by
  cases x with
  | zero => exact id
  | pos a | neg a => exact Cut.irrefl a

private theorem trans_lt (h : x < y) (k : y < z) : x < z := by
  change lt x y at h
  change lt y z at k
  change lt x z
  cases x <;> cases y <;> cases z <;> simp [lt] at *
  · exact theorem_126 h k
  · exact theorem_126 k h

theorem theorem_167 (x y : Real N) : Peano.ExactlyOneOf (x = y) (x > y) (x < y) := by
  refine ⟨order_cases x y, ?_, ?_, fun g l => irrefl x (trans_lt l g)⟩
  · rintro rfl; exact irrefl _
  · rintro rfl; exact irrefl _

theorem theorem_168 : x > y ↔ y < x := Iff.rfl

/-- Definitions 47–48. -/
instance : LE (Real N) := ⟨fun x y => x < y ∨ x = y⟩

theorem theorem_169 (x : Real N) :
    (x > 0 ↔ ∃ a, x = pos a) ∧ (x < 0 ↔ ∃ a, x = neg a) := by
  change (lt zero x ↔ _) ∧ (lt x zero ↔ _)
  cases x <;> simp [lt]

theorem theorem_170 (x : Real N) : abs x ≥ 0 := by
  cases x with
  | zero => exact Or.inr rfl
  | pos _ | neg _ => exact Or.inl trivial

theorem theorem_171 (h : x < y) (k : y < z) : x < z := trans_lt h k

theorem theorem_172 (h : (x ≤ y ∧ y < z) ∨ (x < y ∧ y ≤ z)) : x < z := by
  rcases h with ⟨l | rfl, r⟩ | ⟨l, r | rfl⟩
  · exact theorem_171 l r
  · exact r
  · exact theorem_171 l r
  · exact l

theorem theorem_173 (h : x ≤ y) (k : y ≤ z) : x ≤ z := by
  rcases k with k | rfl
  · exact Or.inl (theorem_172 (.inl ⟨h, k⟩))
  · exact h

/-- Definitions 49–51. -/
def Rational : Real N → Prop
  | zero => True
  | pos a | neg a => a.Rational

def Irrational (x : Real N) : Prop := ¬ Rational x

def Integral : Real N → Prop
  | zero => True
  | pos a | neg a => a.Integral

theorem theorem_174 (h : Integral x) : Rational x := by
  cases x with
  | zero => trivial
  | pos a | neg a =>
    obtain ⟨n, e⟩ := h
    exact ⟨QPos.embed n, e⟩

end Real
end Gdax
