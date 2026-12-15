import Gdax.Chapter5.Arithmetic

/-! # Chapter 5, §§4–6. Subtraction, division, and conjugation -/

namespace Gdax.Complex

variable {N : Type} [Peano N] (x y z u : Complex N)

@[simp] theorem theorem_230 : x - y + y = x := by rw [theorem_209, (theorem_212 x y).1]
@[simp] theorem theorem_231 : x + y - y = x := by ext <;> simp

theorem theorem_232 : x - (x - y) = y := by
  rw [theorem_218, theorem_219, theorem_209, theorem_230]

theorem theorem_233 : x - y - z = x - (y + z) := by
  rw [theorem_218, theorem_218, theorem_218, theorem_217, theorem_211]

theorem theorem_234 : x + y - z = x + (y - z) := theorem_211 x y (-z)

theorem theorem_235 : x - y + z = x - (y - z) := by
  rw [theorem_218, theorem_218, theorem_219, theorem_218]
  ac_rfl

theorem theorem_236 : (x + z) - (y + z) = x - y := by ext <;> simp [Real.sub_shift]

theorem theorem_237 : (x - y) + (z - u) = (x + z) - (y + u) := by
  simp only [theorem_218, theorem_217]
  ac_rfl

theorem theorem_238 : (x - y) - (z - u) = (x + u) - (y + z) := by
  rw [theorem_218, theorem_219, theorem_237]

theorem theorem_239 : x - y = z - u ↔ x + u = y + z := by
  rw [← theorem_213, theorem_238, theorem_213]

@[simp] theorem theorem_240 (hy : y ≠ 0) : divide x y hy * y = x := by
  rw [theorem_220]
  exact (Classical.choose_spec (theorem_229 x hy)).1

@[simp] theorem mul_div (hy : y ≠ 0) : y * divide x y hy = x :=
  (Classical.choose_spec (theorem_229 x hy)).1

variable {x y z u}

theorem mul_ne (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 :=
  fun e => ((theorem_221 _ _).mp e).elim hx hy

theorem div_ne (hx : x ≠ 0) (hy : y ≠ 0) : divide x y hy ≠ 0 := by
  intro h
  have e := theorem_240 x y hy
  rw [h, zero_mul] at e
  exact hx e.symm

theorem div_eq (hy : y ≠ 0) : divide x y hy = z ↔ z * y = x := by
  constructor
  · rintro rfl; exact theorem_240 _ _ _
  · intro e
    apply mul_cancel hy
    rw [mul_div, theorem_220 y z, e]

theorem theorem_241 (x : Complex N) (hy : y ≠ 0) : divide (x * y) y hy = x :=
  (div_eq hy).mpr rfl

theorem theorem_242 (hx : x ≠ 0) (hy : y ≠ 0) :
    divide x (divide x y hy) (div_ne hx hy) = y := (div_eq _).mpr (mul_div _ _ _)

theorem theorem_243 (x : Complex N) (hy : y ≠ 0) (hz : z ≠ 0) :
    divide (divide x y hy) z hz = divide x (y * z) (mul_ne hy hz) := by
  symm
  apply (div_eq _).mpr
  rw [theorem_220 y z, ← theorem_226, theorem_240, theorem_240]

theorem theorem_244 (x y : Complex N) (hz : z ≠ 0) :
    divide (x * y) z hz = x * divide y z hz := by
  apply (div_eq _).mpr
  rw [theorem_226, theorem_240]

theorem theorem_245 (x : Complex N) (hy : y ≠ 0) (hz : z ≠ 0) :
    divide x y hy * z = divide x (divide y z hz) (div_ne hy hz) := by
  symm
  apply (div_eq _).mpr
  rw [theorem_226, mul_div, theorem_240]

theorem theorem_246 (x : Complex N) (hy : y ≠ 0) (hz : z ≠ 0) :
    divide (x * z) (y * z) (mul_ne hy hz) = divide x y hy := by
  apply (div_eq _).mpr
  rw [← theorem_226, theorem_240]

theorem theorem_247 (x z : Complex N) (hy : y ≠ 0) (hu : u ≠ 0) :
    divide x y hy * divide z u hu = divide (x * z) (y * u) (mul_ne hy hu) := by
  symm
  apply (div_eq _).mpr
  calc
    _ = divide x y hy * y * (divide z u hu * u) := by ac_rfl
    _ = _ := by simp

theorem theorem_248 (x : Complex N) (hy : y ≠ 0) (hz : z ≠ 0) (hu : u ≠ 0) :
    divide (divide x y hy) (divide z u hu) (div_ne hz hu) =
      divide (x * u) (y * z) (mul_ne hy hz) := by
  rw [← theorem_245 _ hz hu, theorem_243, theorem_220, ← theorem_244, theorem_220 u x]

theorem theorem_249 (hx : x ≠ 0) : divide 0 x hx = 0 := (div_eq _).mpr (zero_mul _)
theorem theorem_250 (hx : x ≠ 0) : divide x x hx = 1 := (div_eq _).mpr (one_mul _)

theorem theorem_251 (x : Complex N) (hy : y ≠ 0) : divide x y hy = 1 ↔ x = y := by
  rw [div_eq, one_mul, eq_comm]

private theorem scale_left (z : Complex N) (hy : y ≠ 0) (hu : u ≠ 0) :
    divide (y * z) (y * u) (mul_ne hy hu) = divide z u hu := by
  apply (div_eq _).mpr
  rw [theorem_220 y u, ← theorem_226, theorem_240, theorem_220]

theorem theorem_252 (x z : Complex N) (hy : y ≠ 0) (hu : u ≠ 0) :
    divide x y hy = divide z u hu ↔ x * u = y * z := by
  rw [← theorem_246 x hy hu, ← scale_left z hy hu]
  constructor
  · intro e
    exact (theorem_240 _ _ _).symm.trans ((congrArg (· * (y * u)) e).trans (theorem_240 _ _ _))
  · intro e; rw [e]

theorem theorem_253 (x z : Complex N) (hy : y ≠ 0) :
    divide x y hy + divide z y hy = divide (x + z) y hy := by
  symm
  apply (div_eq _).mpr
  rw [theorem_220, theorem_227, mul_div, mul_div]

theorem theorem_254 (x z : Complex N) (hy : y ≠ 0) (hu : u ≠ 0) :
    divide x y hy + divide z u hu = divide (x * u + y * z) (y * u) (mul_ne hy hu) := by
  rw [← theorem_246 x hy hu, ← scale_left z hy hu, theorem_253]

theorem theorem_255 (x z : Complex N) (hy : y ≠ 0) :
    divide x y hy - divide z y hy = divide (x - z) y hy := by
  symm
  apply (div_eq _).mpr
  rw [theorem_220, theorem_228, mul_div, mul_div]

theorem theorem_256 (x z : Complex N) (hy : y ≠ 0) (hu : u ≠ 0) :
    divide x y hy - divide z u hu = divide (x * u - y * z) (y * u) (mul_ne hy hu) := by
  rw [← theorem_246 x hy hu, ← scale_left z hy hu, theorem_255]

@[simp] theorem theorem_257 (x : Complex N) : conj (conj x) = x := by ext <;> simp [conj]

theorem theorem_258 (x : Complex N) : conj x = 0 ↔ x = 0 := by
  constructor
  · intro h; rw [← theorem_257 x, h]; rfl
  · rintro rfl; rfl

theorem theorem_259 (x : Complex N) : conj x = x ↔ ∃ a, x = ofReal a := by
  constructor
  · intro e
    have h : -x.im = x.im := congrArg im e
    refine ⟨x.re, Complex.ext rfl ?_⟩
    change x.im = 0
    rcases (Real.theorem_167 x.im 0).1 with q | g | l
    · exact q
    · have k := (Real.theorem_176 _).1 g
      rw [h] at k
      exact False.elim ((Real.theorem_167 _ _).2.2.2 g k)
    · have k := (Real.theorem_176 _).2.2 l
      rw [h] at k
      exact False.elim ((Real.theorem_167 _ _).2.2.2 k l)
  · rintro ⟨a, rfl⟩; rfl

theorem theorem_260 (x y : Complex N) : conj (x + y) = conj x + conj y := by
  ext <;> simp [conj, Real.theorem_180]

theorem theorem_261 (x y : Complex N) : conj (x * y) = conj x * conj y := by
  ext <;> simp [conj, Real.theorem_198, Real.theorem_180,
    (Real.theorem_197 _ _).1, (Real.theorem_197 _ _).2]

theorem theorem_262 (x y : Complex N) : conj (x - y) = conj x - conj y := by
  ext <;> simp [conj, Real.sub_def, Real.theorem_180]

theorem theorem_263 (x : Complex N) (hy : y ≠ 0) :
    conj (divide x y hy) = divide (conj x) (conj y) (fun e => hy ((theorem_258 y).mp e)) := by
  symm
  apply (div_eq _).mpr
  rw [← theorem_261, theorem_240]

end Gdax.Complex
