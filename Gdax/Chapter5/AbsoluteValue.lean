import Gdax.Chapter5.Division

/-! # Chapter 5, §7. Square roots and absolute values -/

namespace Gdax.Complex
open Real

variable {N : Type} [Peano N] {x y : Complex N} {a b : Real N}

theorem nonneg_add (ha : a ≥ 0) (hb : b ≥ 0) : a + b ≥ 0 := by
  have h := theorem_191 ha hb
  rw [Real.zero_add] at h
  exact h

theorem nonneg_mul (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  rcases ha with ha | e
  · rcases hb with hb | e
    · exact Or.inl (mul_pos ha hb)
    · rw [← e, Real.mul_zero]; exact Or.inr rfl
  · rw [← e, Real.zero_mul]; exact Or.inr rfl

/-- Definitions 66–67. Use the positive square root constructed in §3.5. -/
def sqrt (a : Real N) (ha : a ≥ 0) : Real N :=
  match a with
  | pos t => pos (Cut.root t)
  | zero => zero
  | neg _ => False.elim (ha.elim (fun h => h) (fun e => nomatch e))

theorem sqrt_spec (a : Real N) (ha : a ≥ 0) :
    sqrt a ha ≥ 0 ∧ sqrt a ha * sqrt a ha = a := by
  cases a with
  | pos t => exact ⟨Or.inl trivial, congrArg pos (Cut.root_spec t)⟩
  | zero => exact ⟨Or.inr rfl, rfl⟩
  | neg _ => exact False.elim (ha.elim (fun h => h) (fun e => nomatch e))

/-- Definition 68. -/
noncomputable def abs (x : Complex N) : Real N :=
  sqrt x.normSq (nonneg_add (sq_nonneg _) (sq_nonneg _))

theorem abs_nonneg (x : Complex N) : abs x ≥ 0 := (sqrt_spec _ _).1
theorem abs_sq (x : Complex N) : abs x * abs x = x.normSq := (sqrt_spec _ _).2

theorem theorem_264 (x : Complex N) :
    (x ≠ 0 → abs x > 0) ∧ (x = 0 → abs x = 0) := by
  constructor
  · intro h
    rcases abs_nonneg x with l | e
    · exact l
    · have k := abs_sq x
      rw [← e, Real.zero_mul] at k
      exact False.elim ((theorem_167 _ _).2.1 k.symm (normSq_pos h))
  · rintro rfl
    rfl

private theorem sq_incr (ha : a ≥ 0) (h : a < b) : a * a < b * b := by
  rcases ha with l | e
  · have p := (theorem_203 h a).1 l
    have q := (theorem_203 h b).1 (theorem_171 l h)
    rw [theorem_194 b a] at p
    exact theorem_171 p q
  · rw [← e] at h ⊢
    rw [Real.zero_mul]
    exact sq_pos (fun k => (theorem_167 _ _).2.2.1 k.symm h)

theorem sq_le (hb : b ≥ 0) (h : a * a ≤ b * b) : a ≤ b := by
  rcases (theorem_167 a b).1 with e | g | l
  · exact Or.inr e
  · exact False.elim (Real.irrefl _ (theorem_172 (.inl ⟨h, sq_incr hb g⟩)))
  · exact Or.inl l

theorem real_abs_sq (a : Real N) : Real.abs a * Real.abs a = a * a := by cases a <;> rfl

theorem theorem_265 (x : Complex N) : abs x ≥ Real.abs x.re ∧ abs x ≥ Real.abs x.im := by
  have le (a b : Real N) : a * a ≤ a * a + b * b := by
    have k := theorem_191 (show a * a ≥ a * a from Or.inr rfl) (sq_nonneg b)
    rwa [Real.add_zero] at k
  constructor <;> apply sq_le (abs_nonneg x) <;> rw [abs_sq, real_abs_sq, normSq]
  · exact le _ _
  · rw [theorem_175]; exact le _ _

theorem ofReal_mul (a b : Real N) : ofReal (a * b) = ofReal a * ofReal b := by
  ext <;> simp [ofReal, Real.sub_def]

theorem ofReal_inj (h : ofReal a = ofReal b) : a = b := congrArg re h

theorem sq_unique (ha : a ≥ 0) (hb : b ≥ 0) (e : a * a = b * b) : a = b := by
  rcases (theorem_167 a b).1 with q | g | l
  · exact q
  · exact False.elim ((theorem_167 _ _).2.1 e (sq_incr hb g))
  · exact False.elim ((theorem_167 _ _).2.2.1 e (sq_incr ha l))

theorem theorem_266 (h : ofReal a * ofReal a = ofReal b * ofReal b)
    (ha : a ≥ 0) (hb : b ≥ 0) : a = b := by
  rw [← ofReal_mul, ← ofReal_mul] at h
  exact sq_unique ha hb (ofReal_inj h)

theorem theorem_267 (x : Complex N) : ofReal (abs x) * ofReal (abs x) = x * conj x := by
  rw [← ofReal_mul, abs_sq, mul_conj]

theorem theorem_268 (x y : Complex N) : abs (x * y) = abs x * abs y := by
  refine theorem_266 ?_ (abs_nonneg _) (nonneg_mul (abs_nonneg _) (abs_nonneg _))
  rw [theorem_267, theorem_261, ofReal_mul]
  calc
    _ = (x * conj x) * (y * conj y) := by ac_rfl
    _ = _ := by rw [← theorem_267, ← theorem_267]; ac_rfl

theorem abs_ne (h : y ≠ 0) : abs y ≠ 0 :=
  fun e => (theorem_167 _ _).2.1 e ((theorem_264 y).1 h)

theorem theorem_269 (x : Complex N) (hy : y ≠ 0) :
    abs (divide x y hy) = Real.divide (abs x) (abs y) (abs_ne hy) := by
  apply Real.mul_cancel (abs_ne hy)
  rw [← theorem_268, mul_div, divide_spec]

theorem real_le_abs (a : Real N) : a ≤ Real.abs a := by
  cases a with
  | neg _ => exact Or.inl trivial
  | zero | pos _ => exact Or.inr rfl

theorem theorem_270 (h : x + y = 1) : abs x + abs y ≥ 1 := by
  have bound (w : Complex N) := theorem_173 (real_le_abs w.re) (theorem_265 w).1
  have l := theorem_191 (bound x) (bound y)
  rw [← re_add, h, re_one] at l
  exact l

theorem theorem_271 (x y : Complex N) : abs (x + y) ≤ abs x + abs y := by
  by_cases h : x + y = 0
  · rw [(theorem_264 _).2 h]
    exact nonneg_add (abs_nonneg _) (abs_nonneg _)
  have k := theorem_270 ((theorem_253 x y h).trans (theorem_250 h))
  have p := (theorem_264 _).1 h
  have l : (1 : Real N) * abs (x+y) ≤
      (abs (divide x (x+y) h) + abs (divide y (x+y) h)) * abs (x+y) := by
    rcases k with g | e
    · exact Or.inl ((theorem_203 g _).1 p)
    · exact Or.inr (congrArg (· * abs (x+y)) e)
  rw [Real.one_mul, Real.add_mul, ← theorem_268, ← theorem_268, theorem_240, theorem_240] at l
  exact l

theorem theorem_272 (x : Complex N) : abs (-x) = abs x := by
  apply sq_unique (abs_nonneg _) (abs_nonneg _)
  simp [abs_sq, normSq, theorem_198]

theorem theorem_273 (x y : Complex N) : abs (x - y) ≥ Real.abs (abs x - abs y) := by
  have bound (a b : Complex N) : abs a - abs b ≤ abs (a - b) := by
    have k := theorem_271 (a - b) b
    rw [theorem_230] at k
    rcases k with l | e
    · apply Or.inl
      apply (theorem_188 _ _ (abs b)).2.2.mp
      rw [sub_add]
      exact l
    · rw [e, add_sub]
      exact Or.inr rfl
  have l := bound x y
  have r := bound y x
  rw [← theorem_181 x.abs y.abs, ← theorem_219 x y, theorem_272] at r
  generalize abs x - abs y = d at *
  cases d with
  | pos _ | zero => exact l
  | neg _ => exact r

end Gdax.Complex
