import Gdax.Chapter3.Addition

/-! # Chapter 3, §4. Multiplication of cuts -/

namespace Gdax.Cut
open QPos

variable {N : Type} [Peano N] {A B C D : Cut N}

noncomputable def product : Operation N where
  op := (· * ·)
  comm := theorem_102
  assoc := theorem_103
  mono := fun h z => (theorem_105 _ _ z).2.2 h
  split := by
    intro x y z h
    have l : z / y < x := (theorem_106 _ _ y).2.2 (by rw [div_mul]; exact h)
    obtain ⟨a, left, right⟩ := theorem_91 l
    have k := (theorem_105 _ _ y).2.2 left
    rw [div_mul] at k
    exact ⟨a, z / a, right, cancel_mul (a := a) (by rw [mul_div]; exact k), (mul_div z a).symm⟩
  extend := fun {a _ z} _ => ⟨z / a, mul_div z a⟩

/-- Definition 36. -/
noncomputable instance : Mul (Cut N) := ⟨product.lift⟩

theorem theorem_141 (A B : Cut N) : (A * B).lower = product.image A B ∧
    ∀ x y, ¬ A.lower x → ¬ B.lower y → ¬ (A * B).lower (x * y) := product.spec A B

theorem theorem_142 (A B : Cut N) : A * B = B * A := product.lift_comm A B
theorem theorem_143 (A B C : Cut N) : A * B * C = A * (B * C) := product.lift_assoc A B C

theorem theorem_144 (A B C : Cut N) : A * (B + C) = A * B + A * C := by
  apply ext
  intro t
  constructor
  · rintro ⟨x, _, a, ⟨y, z, b, c, rfl⟩, rfl⟩
    exact ⟨_, _, ⟨x, y, a, b, rfl⟩, ⟨x, z, a, c, rfl⟩, theorem_104 x y z⟩
  · rintro ⟨_, _, ⟨x, y, a, b, rfl⟩, ⟨w, z, a', c, rfl⟩, rfl⟩
    obtain ⟨u, hu, l, r⟩ : ∃ u, A.lower u ∧ x < u ∧ w < u := by
      rcases QPos.total x w with k | k
      · obtain ⟨u, h, p⟩ := A.raise a'
        exact ⟨u, h, theorem_87 (.inl ⟨k, p⟩), p⟩
      · obtain ⟨u, h, p⟩ := A.raise a
        exact ⟨u, h, p, theorem_87 (.inl ⟨k, p⟩)⟩
    apply (A * (B + C)).down (y := u * (y + z)) ⟨u, _, hu, ⟨y, z, b, c, rfl⟩, rfl⟩
    rw [theorem_104]
    exact theorem_98 ((theorem_105 _ _ y).2.2 l) ((theorem_105 _ _ z).2.2 r)

/-- Choose d so that xd < (y-x)s. A crossing a, a+d with s ≤ a then
satisfies x(a+d) < ya. -/
theorem product_gap : (product (N := N)).Gap := by
  intro C x y h
  obtain ⟨s, hs⟩ := C.inhabited
  obtain ⟨v, hv, _⟩ := theorem_101 h
  obtain ⟨d, hd⟩ := theorem_90 (v * s / x)
  obtain ⟨a, l, ha, hb⟩ := crossing C d s hs
  have k := mul_right hd x
  rw [mul_div] at k
  have va : v * s ≤ v * a := theorem_109 (Or.inr rfl) l
  refine ⟨a, a + d, ha, hb, ?_⟩
  change x * (a + d) < y * a
  rw [theorem_104, ← hv, theorem_102 (x + v), theorem_104,
      theorem_102 a x, theorem_102 a v]
  exact add_right (theorem_87 (.inr ⟨k, va⟩)) _

theorem theorem_145 (A B C : Cut N) : (A > B → A * C > B * C) ∧
    (A = B → A * C = B * C) ∧ (A < B → A * C < B * C) :=
  let h := Operation.compare product_gap A B C
  ⟨h.1.mpr, h.2.1.mpr, h.2.2.mpr⟩

theorem theorem_146 (A B C : Cut N) : (A * C > B * C → A > B) ∧
    (A * C = B * C → A = B) ∧ (A * C < B * C → A < B) :=
  let h := Operation.compare product_gap A B C
  ⟨h.1.mp, h.2.1.mp, h.2.2.mp⟩

theorem theorem_147 (h : A > B) (k : C > D) : A * C > B * D :=
  Operation.strict_both product_gap h k

theorem theorem_148 (h : (A ≥ B ∧ C > D) ∨ (A > B ∧ C ≥ D)) : A * C > B * D :=
  Operation.mixed product_gap h

theorem theorem_149 (h : A ≥ B) (k : C ≥ D) : A * C ≥ B * D :=
  Operation.weak product_gap h k

/-- Theorem 150 and Definition 37. -/
def principal (r : QPos N) : Cut N where
  lower := (· < r)
  inhabited := theorem_90 r
  proper := ⟨r, QPos.irrefl r⟩
  down := fun a b => theorem_86 b a
  raise := by
    intro x h
    obtain ⟨y, l, k⟩ := theorem_91 h
    exact ⟨y, k, l⟩

theorem theorem_150 (r : QPos N) : ∃ A : Cut N, ∀ x, A.lower x ↔ x < r :=
  ⟨principal r, fun _ => Iff.rfl⟩

instance : OfNat (Cut N) 1 := ⟨principal 1⟩

theorem theorem_151 (A : Cut N) : A * 1 = A := by
  apply ext
  intro x
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have h := mul_right (show b < 1 from hb) a
    rw [mul_one] at h
    exact A.down ha h
  · intro hx
    obtain ⟨a, ha, l⟩ := A.raise hx
    have h : x / a < 1 := cancel_mul (a := a) (by rw [mul_div, mul_one]; exact l)
    exact ⟨a, x / a, ha, h, (mul_div x a).symm⟩

theorem theorem_152 (A : Cut N) : ∃ V, A * V = 1 := by
  obtain ⟨v, h, _⟩ := Operation.solve product_gap A 1
    (fun x hx => ⟨x, Or.inr rfl, hx, fun a _ => ⟨x / a, mul_div x a⟩⟩)
  exact ⟨v, h⟩

theorem theorem_153 (A B : Cut N) : Peano.UniqueSolution (fun V => B * V = A) := by
  obtain ⟨v, hv⟩ := theorem_152 B
  have h : B * (A * v) = A := by
    rw [theorem_142 A v, ← theorem_143, hv, theorem_142, theorem_151]
  refine ⟨_, h, ?_⟩
  intro w hw
  apply (theorem_146 _ _ B).2.1
  rw [theorem_142 w, theorem_142 (A * v), hw, h]

/-- Definition 38. -/
noncomputable instance : Div (Cut N) := ⟨fun A B => Classical.choose (theorem_153 A B)⟩

theorem mul_div (A B : Cut N) : B * (A / B) = A :=
  (Classical.choose_spec (theorem_153 A B)).1

end Gdax.Cut
