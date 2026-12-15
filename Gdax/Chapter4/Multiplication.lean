import Gdax.Chapter4.Addition

/-! # Chapter 4, §4. Multiplication and division -/

namespace Gdax.Real
open Cut

variable {N : Type} [Peano N] {x y z : Real N}

/-- Definition 55. -/
noncomputable def mul : Real N → Real N → Real N
  | pos a, pos b | neg a, neg b => pos (a * b)
  | pos a, neg b | neg a, pos b => neg (a * b)
  | _, _ => zero

noncomputable instance : Mul (Real N) := ⟨mul⟩

theorem theorem_192 (x y : Real N) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  change mul x y = zero ↔ x = zero ∨ y = zero
  cases x <;> cases y <;> simp [mul]

theorem theorem_193 (x y : Real N) : abs (x * y) = abs x * abs y := by
  cases x <;> cases y <;> rfl

theorem theorem_194 (x y : Real N) : x * y = y * x := by
  change mul x y = mul y x
  cases x <;> cases y <;> simp [mul, theorem_142]

@[simp] theorem theorem_195 (x : Real N) : x * 1 = x := by
  change mul x (pos 1) = x
  cases x <;> simp [mul, theorem_151]

@[simp] theorem one_mul (x : Real N) : 1 * x = x := by rw [theorem_194, theorem_195]
@[simp] theorem zero_mul (x : Real N) : 0 * x = 0 := by cases x <;> rfl
@[simp] theorem mul_zero (x : Real N) : x * 0 = 0 := by cases x <;> rfl

theorem theorem_196 (hx : x ≠ 0) (hy : y ≠ 0) :
    ((x > 0 ∧ y > 0) ∨ (x < 0 ∧ y < 0) → x * y = abs x * abs y) ∧
    ((x > 0 ∧ y < 0) ∨ (x < 0 ∧ y > 0) → x * y = -(abs x * abs y)) := by
  change x ≠ zero at hx
  change y ≠ zero at hy
  change ((lt zero x ∧ lt zero y) ∨ (lt x zero ∧ lt y zero) → _) ∧
    ((lt zero x ∧ lt y zero) ∨ (lt x zero ∧ lt zero y) → _)
  cases x <;> cases y <;> simp [lt] at * <;> rfl

theorem theorem_197 (x y : Real N) : -x * y = -(x * y) ∧ x * -y = -(x * y) := by
  cases x <;> cases y <;> exact ⟨rfl, rfl⟩

theorem theorem_198 (x y : Real N) : -x * -y = x * y := by
  rw [(theorem_197 _ _).1, (theorem_197 _ _).2, theorem_177]

theorem theorem_199 (x y z : Real N) : x * y * z = x * (y * z) := by
  change mul (mul x y) z = mul x (mul y z)
  cases x <;> cases y <;> cases z <;> simp [mul, theorem_143]

instance : Std.Commutative (α := Real N) (· * ·) := ⟨theorem_194⟩
instance : Std.Associative (α := Real N) (· * ·) := ⟨theorem_199⟩

theorem theorem_200 (a b c : Cut N) :
    pos a * (pos b - pos c) = pos (a * b) - pos (a * c) := by
  change pos a * balance b c = balance (a * b) (a * c)
  rcases Real.split b c with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [bal_zero, bal_zero, mul_zero]
  · rw [bal_pos, theorem_144, bal_pos]; rfl
  · rw [bal_neg, theorem_144, bal_neg]; rfl

theorem theorem_201 (x y z : Real N) : x * (y + z) = x * y + x * z := by
  have aux (a : Cut N) : pos a * (y + z) = pos a * y + pos a * z := by
    obtain ⟨b, c, h⟩ := theorem_184 y
    obtain ⟨d, e, k⟩ := theorem_184 z
    rw [theorem_185 h k, h, k, theorem_200, theorem_200, theorem_200,
        theorem_144, theorem_144, theorem_185 rfl rfl]
  cases x with
  | zero => change (0 : Real N) * (y + z) = 0 * y + 0 * z; simp
  | pos a => exact aux a
  | neg a =>
    change -pos a * (y + z) = -pos a * y + -pos a * z
    rw [(theorem_197 _ _).1, aux, theorem_180, (theorem_197 _ _).1, (theorem_197 _ _).1]

theorem theorem_202 (x y z : Real N) : x * (y - z) = x * y - x * z := by
  rw [sub_def, theorem_201, (theorem_197 _ _).2, sub_def]

theorem add_mul (x y z : Real N) : (x + y) * z = x * z + y * z := by
  rw [theorem_194, theorem_201, theorem_194 z x, theorem_194 z y]

theorem sub_mul (x y z : Real N) : (x - y) * z = x * z - y * z := by
  rw [theorem_194, theorem_202, theorem_194 z x, theorem_194 z y]

theorem mul_pos (hx : x > 0) (hy : y > 0) : x * y > 0 := by
  obtain ⟨a, rfl⟩ := (theorem_169 _).1.mp hx
  obtain ⟨b, rfl⟩ := (theorem_169 _).1.mp hy
  trivial

theorem theorem_203 (h : x > y) (z : Real N) :
    (z > 0 → x * z > y * z) ∧ (z = 0 → x * z = y * z) ∧ (z < 0 → x * z < y * z) := by
  have aux (w : Real N) (hw : w > 0) : x * w > y * w := by
    apply (sub_pos _ _).mp
    rw [← sub_mul]
    exact mul_pos ((sub_pos _ _).mpr h) hw
  refine ⟨aux z, ?_, ?_⟩
  · rintro rfl; simp
  · intro hz
    have k := aux (-z) ((theorem_176 z).2.2 hz)
    rw [(theorem_197 _ _).2, (theorem_197 _ _).2] at k
    simpa using (theorem_183 _ _).1 k

theorem mul_cancel (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  have e : x * (y - z) = 0 := by rw [theorem_202, h, sub_def, theorem_179]
  exact (theorem_182 _ _).2.1.mp (((theorem_192 _ _).mp e).resolve_left hx)

theorem theorem_204 (x : Real N) (hy : y ≠ 0) :
    Peano.UniqueSolution (fun u => y * u = x) := by
  have invert : ∃ v, y * v = 1 := by
    cases y with
    | zero => exact False.elim (hy rfl)
    | pos a => exact ⟨pos (1 / a), congrArg pos (Cut.mul_div 1 a)⟩
    | neg a => exact ⟨neg (1 / a), congrArg pos (Cut.mul_div 1 a)⟩
  obtain ⟨v, hv⟩ := invert
  have h : y * (v * x) = x := by rw [← theorem_199, hv, one_mul]
  exact ⟨_, h, fun _ e => mul_cancel hy (e.trans h.symm)⟩

/-- Definition 56. Division requires a proof that the denominator is nonzero. -/
noncomputable def divide (x y : Real N) (h : y ≠ 0) :=
  Classical.choose (theorem_204 x h)

theorem divide_spec (x y : Real N) (h : y ≠ 0) : y * divide x y h = x :=
  (Classical.choose_spec (theorem_204 x h)).1

end Gdax.Real
