import Gdax.Chapter4.Completeness

/-! # Chapter 5, §§1–3. Complex arithmetic -/

namespace Gdax

/-- Definition 57. -/
@[ext] structure Complex (N : Type) [Peano N] where
  re : Real N
  im : Real N

namespace Complex
open Real

variable {N : Type} [Peano N] {x y z : Complex N}

/-- Definitions 58–59. -/
instance : OfNat (Complex N) 0 := ⟨⟨0,0⟩⟩
instance : OfNat (Complex N) 1 := ⟨⟨1,0⟩⟩

theorem theorem_206 (x : Complex N) : x = x := rfl
theorem theorem_207 (h : x = y) : y = x := h.symm
theorem theorem_208 (h : x = y) (k : y = z) : x = z := h.trans k

/-- Definition 60. -/
noncomputable instance : Add (Complex N) :=
  ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩

@[simp] theorem re_zero : (0 : Complex N).re = 0 := rfl
@[simp] theorem im_zero : (0 : Complex N).im = 0 := rfl
@[simp] theorem re_one : (1 : Complex N).re = 1 := rfl
@[simp] theorem im_one : (1 : Complex N).im = 0 := rfl
@[simp] theorem re_add (x y : Complex N) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Complex N) : (x + y).im = x.im + y.im := rfl

theorem theorem_209 (x y : Complex N) : x + y = y + x := by
  ext <;> simp [theorem_175]

@[simp] theorem theorem_210 (x : Complex N) : x + 0 = x := by ext <;> simp
@[simp] theorem zero_add (x : Complex N) : 0 + x = x := by rw [theorem_209, theorem_210]

theorem theorem_211 (x y z : Complex N) : x + y + z = x + (y + z) := by
  ext <;> simp [theorem_186]

instance : Std.Commutative (α := Complex N) (· + ·) := ⟨theorem_209⟩
instance : Std.Associative (α := Complex N) (· + ·) := ⟨theorem_211⟩

/-- Definition 61. -/
noncomputable instance : Sub (Complex N) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩

@[simp] theorem re_sub (x y : Complex N) : (x - y).re = x.re - y.re := rfl
@[simp] theorem im_sub (x y : Complex N) : (x - y).im = x.im - y.im := rfl

theorem theorem_212 (x y : Complex N) :
    y + (x - y) = x ∧ Peano.UniqueSolution (fun u => y + u = x) := by
  have h : y + (x - y) = x := by rw [theorem_209]; ext <;> simp
  refine ⟨h, _, h, ?_⟩
  intro u e
  rw [← e, theorem_209]
  ext <;> simp

theorem theorem_213 (x y : Complex N) : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have k := (theorem_212 x y).1
    rw [h, theorem_210] at k
    exact k.symm
  · rintro rfl; ext <;> simp [Real.sub_def]

/-- Definition 62. -/
instance : Neg (Complex N) := ⟨fun x => ⟨-x.re, -x.im⟩⟩

theorem theorem_214 (a b : Real N) : -(mk a b) = mk (-a) (-b) := rfl
@[simp] theorem re_neg (x : Complex N) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Complex N) : (-x).im = -x.im := rfl

@[simp] theorem theorem_215 (x : Complex N) : - -x = x := by ext <;> simp
@[simp] theorem theorem_216 (x : Complex N) : x + -x = 0 := by ext <;> simp
theorem theorem_217 (x y : Complex N) : -(x + y) = -x + -y := by ext <;> simp [theorem_180]
theorem theorem_218 (x y : Complex N) : x - y = x + -y := rfl
theorem theorem_219 (x y : Complex N) : -(x - y) = y - x := by ext <;> simp [theorem_181]

/-- Definition 63. -/
noncomputable instance : Mul (Complex N) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] theorem re_mul (x y : Complex N) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem im_mul (x y : Complex N) : (x * y).im = x.re * y.im + x.im * y.re := rfl

theorem theorem_220 (x y : Complex N) : x * y = y * x := by
  ext <;> simp [theorem_194, theorem_175]

@[simp] theorem mul_zero (x : Complex N) : x * 0 = 0 := by ext <;> simp [Real.sub_def]
@[simp] theorem zero_mul (x : Complex N) : 0 * x = 0 := by rw [theorem_220, mul_zero]
@[simp] theorem theorem_222 (x : Complex N) : x * 1 = x := by ext <;> simp [Real.sub_def]
@[simp] theorem one_mul (x : Complex N) : 1 * x = x := by rw [theorem_220, theorem_222]

theorem theorem_224 (x y : Complex N) : -x * y = -(x * y) ∧ x * -y = -(x * y) := by
  constructor <;> ext <;>
    simp [Real.sub_def, (theorem_197 _ _).1, (theorem_197 _ _).2, theorem_180]

theorem theorem_223 (x : Complex N) : x * -1 = -x := by rw [(theorem_224 _ _).2, theorem_222]

theorem theorem_225 (x y : Complex N) : -x * -y = x * y := by
  rw [(theorem_224 _ _).1, (theorem_224 _ _).2, theorem_215]

theorem theorem_226 (x y z : Complex N) : x * y * z = x * (y * z) := by
  ext <;> simp [Real.sub_def, Real.add_mul, theorem_201, theorem_180,
    (theorem_197 _ _).1, (theorem_197 _ _).2, theorem_199] <;> ac_rfl

instance : Std.Commutative (α := Complex N) (· * ·) := ⟨theorem_220⟩
instance : Std.Associative (α := Complex N) (· * ·) := ⟨theorem_226⟩

theorem theorem_227 (x y z : Complex N) : x * (y + z) = x * y + x * z := by
  ext <;> simp [Real.sub_def, theorem_201, theorem_180] <;> ac_rfl

theorem theorem_228 (x y z : Complex N) : x * (y - z) = x * y - x * z := by
  rw [theorem_218, theorem_227, (theorem_224 _ _).2, theorem_218]

def ofReal (a : Real N) : Complex N := ⟨a, 0⟩

/-- Definition 65, used here to construct the reciprocal. -/
def conj (x : Complex N) : Complex N := ⟨x.re, -x.im⟩

noncomputable def normSq (x : Complex N) : Real N := x.re * x.re + x.im * x.im

theorem mul_conj (x : Complex N) : x * conj x = ofReal x.normSq := by
  ext <;> simp [ofReal, conj, normSq, Real.sub_def, (theorem_197 _ _).2]
  rw [theorem_194, theorem_175, theorem_179]

theorem sq_pos {a : Real N} (h : a ≠ 0) : a * a > 0 := by
  cases a with
  | zero => exact False.elim (h rfl)
  | pos _ | neg _ => trivial

theorem sq_nonneg (a : Real N) : a * a ≥ 0 := by
  by_cases h : a = 0
  · rw [h, Real.zero_mul]; exact Or.inr rfl
  · exact Or.inl (sq_pos h)

theorem normSq_pos (h : x ≠ 0) : x.normSq > 0 := by
  unfold normSq
  by_cases e : x.re = 0
  · have hi : x.im ≠ 0 := fun k => h (Complex.ext e k)
    rw [e, Real.zero_mul, Real.zero_add]
    exact sq_pos hi
  · have l := theorem_190 (Or.inr ⟨sq_pos e, sq_nonneg x.im⟩)
    rw [Real.zero_add] at l
    exact l

theorem inverse_exists (h : x ≠ 0) : ∃ w, x * w = 1 := by
  have ne : x.normSq ≠ 0 := fun e => (theorem_167 _ _).2.1 e (normSq_pos h)
  obtain ⟨t, ht, _⟩ := theorem_204 1 ne
  refine ⟨conj x * ofReal t, ?_⟩
  rw [← theorem_226, mul_conj]
  ext <;> simp [ofReal, Real.sub_def, ht]

theorem mul_cancel (h : x ≠ 0) (e : x * y = x * z) : y = z := by
  obtain ⟨w, hw⟩ := inverse_exists h
  have k := congrArg (fun t => w * t) e
  rw [theorem_220] at hw
  simpa only [← theorem_226, hw, one_mul] using k

theorem theorem_221 (x y : Complex N) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro e
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr (mul_cancel h (e.trans (mul_zero x).symm))
  · rintro (rfl | rfl) <;> simp

theorem theorem_229 (x : Complex N) (hy : y ≠ 0) : Peano.UniqueSolution (fun u => y * u = x) := by
  obtain ⟨v, hv⟩ := inverse_exists hy
  have h : y * (v * x) = x := by rw [← theorem_226, hv, one_mul]
  exact ⟨_, h, fun _ e => mul_cancel hy (e.trans h.symm)⟩

/-- Definition 64. -/
noncomputable def divide (x y : Complex N) (h : y ≠ 0) :=
  Classical.choose (theorem_229 x h)

end Complex
end Gdax
