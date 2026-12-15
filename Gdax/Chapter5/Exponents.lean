import Gdax.Chapter5.Intervals

/-! # Chapter 5, §9. Integer exponents

An integer is a real number representable as a difference of positive
integers. This gives a direct way to prove the laws for negative powers
without introducing a second arithmetic on the exponents. -/

namespace Gdax.Complex
open Peano
variable {N : Type} [Peano N]

theorem natReal_add (a b : N) : natReal (a + b) = natReal a + natReal b :=
  ofReal_inj ((nat_add a b).trans (ofReal_add _ _).symm)

theorem natReal_mul (a b : N) : natReal (a * b) = natReal a * natReal b := by
  unfold natReal Cut.natural
  rw [← (QPos.theorem_112 a b).2, Cut.principal_mul]
  rfl

theorem natReal_inj {a b : N} (e : natReal a = natReal b) : a = b :=
  nat_inj (congrArg ofReal e)

structure Integer (N : Type) [Peano N] where
  val : Real N
  repr : ∃ p q : N, val = natReal p - natReal q

namespace Integer

@[ext] theorem ext {x y : Integer N} (e : x.val = y.val) : x = y := by
  cases x; cases y; cases e; rfl

noncomputable def diff (p q : N) : Integer N :=
  ⟨natReal p - natReal q, p, q, rfl⟩

theorem cases_diff (x : Integer N) : ∃ p q : N, x = diff p q := by
  obtain ⟨p, q, h⟩ := x.repr
  exact ⟨p, q, ext h⟩

theorem equal {a b c d : N} (h : diff a b = diff c d) : a + d = c + b := by
  apply natReal_inj
  rw [natReal_add, natReal_add]
  have k : natComplex a - natComplex b = natComplex c - natComplex d := by
    have e : natReal a - natReal b = natReal c - natReal d := congrArg val h
    apply Complex.ext
    · exact e
    · rfl
  have k' := (theorem_239 _ _ _ _).mp k
  rw [theorem_209 (natComplex b) (natComplex c)] at k'
  exact congrArg re k'

def nat (a : N) : Integer N :=
  ⟨natReal a, a + 1, 1, by rw [natReal_add, Real.add_sub]⟩

instance : OfNat (Integer N) 1 := ⟨nat 1⟩
instance : OfNat (Integer N) 0 := ⟨⟨0, 1, 1, (Real.theorem_179 _).symm⟩⟩
instance : LT (Integer N) := ⟨fun x y => x.val < y.val⟩

noncomputable instance : Add (Integer N) where
  add x y := ⟨x.val + y.val, by
    obtain ⟨a, b, h⟩ := x.repr
    obtain ⟨c, d, k⟩ := y.repr
    refine ⟨a + c, b + d, ?_⟩
    rw [natReal_add, natReal_add, h, k]
    simp only [Real.sub_def, Real.theorem_180]
    ac_rfl⟩

instance : Neg (Integer N) where
  neg x := ⟨-x.val, by
    obtain ⟨a, b, h⟩ := x.repr
    exact ⟨b, a, by rw [h, Real.theorem_181]⟩⟩

noncomputable instance : Sub (Integer N) := ⟨fun x y => x + -y⟩

noncomputable instance : Mul (Integer N) where
  mul x y := ⟨x.val * y.val, by
    obtain ⟨a, b, h⟩ := x.repr
    obtain ⟨c, d, k⟩ := y.repr
    refine ⟨a * c + b * d, a * d + b * c, ?_⟩
    rw [h, k, natReal_add, natReal_add, natReal_mul, natReal_mul, natReal_mul, natReal_mul,
        Real.sub_mul, Real.theorem_202, Real.theorem_202]
    simp only [Real.sub_def, Real.theorem_180, Real.theorem_177]
    ac_rfl⟩

theorem diff_add (a b c d : N) : diff a b + diff c d = diff (a + c) (b + d) := by
  apply ext
  change (natReal a - natReal b) + (natReal c - natReal d) = natReal (a+c) - natReal (b+d)
  rw [natReal_add, natReal_add]
  simp only [Real.sub_def, Real.theorem_180]
  ac_rfl

theorem sub_add (x y : Integer N) : x - y + y = x := ext (Real.sub_add x.val y.val)

theorem mul_diff (x : Integer N) (a b : N) : x * diff a b = x * nat a - x * nat b :=
  ext (Real.theorem_202 x.val (natReal a) (natReal b))

theorem add_pos {x y : Integer N} (h : x > 0) (k : y > 0) : x + y > 0 := by
  have l := Real.theorem_189 (show x.val > 0 from h) (show y.val > 0 from k)
  rw [Real.zero_add] at l
  exact l

theorem mul_pos {x y : Integer N} (h : x > 0) (k : y > 0) : x * y > 0 :=
  Real.mul_pos (show x.val > 0 from h) (show y.val > 0 from k)

/-- The difference representation gives exactly the integers of Definition 51. -/
theorem integral_iff (r : Real N) : r.Integral ↔ ∃ m : Integer N, m.val = r := by
  constructor
  · intro h
    cases r with
    | zero => exact ⟨0, rfl⟩
    | pos a =>
      obtain ⟨n, rfl⟩ := h
      exact ⟨nat n, rfl⟩
    | neg a =>
      obtain ⟨n, rfl⟩ := h
      exact ⟨-nat n, rfl⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨a, b, h⟩ := m.repr
    rw [h]
    rcases (theorem_9 a b).1 with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [Real.sub_def, Real.theorem_179]; trivial
    · rw [theorem_6, natReal_add, Real.add_sub]
      exact ⟨t, rfl⟩
    · rw [← Real.theorem_181, theorem_6, natReal_add, Real.add_sub]
      exact ⟨t, rfl⟩

end Integer


noncomputable def npow (x : Complex N) (n : N) := prod (fun _ => x) n

theorem npow_one (x : Complex N) : npow x 1 = x := theorem_277 (· * ·) (fun _ => x)

theorem npow_add (x : Complex N) (a b : N) :
    npow x (a + b) = npow x a * npow x b :=
  theorem_281 (· * ·) (fun _ => x) a b

theorem npow_mul (x y : Complex N) (a : N) :
    npow (x * y) a = npow x a * npow y a :=
  theorem_282 (· * ·) (fun _ => x) (fun _ => y) a

theorem npow_zero (n : N) : npow 0 n = 0 :=
  (theorem_289 (fun _ => (0 : Complex N)) n).mpr ⟨1, theorem_24 n, rfl⟩

theorem npow_ne {x : Complex N} (hx : x ≠ 0) (n : N) : npow x n ≠ 0 := by
  intro e
  obtain ⟨_, _, k⟩ := (theorem_289 (fun _ => x) n).mp e
  exact hx k

theorem one_ne : (1 : Complex N) ≠ 0 := fun e =>
  Real.noConfusion (show Real.pos (1 : Cut N) = Real.zero from congrArg re e)

open Integer

private theorem represents (x : Complex N) (hx : x ≠ 0) (m : Integer N) :
    ∃ w, ∀ a b : N, m = diff a b → w = divide (npow x a) (npow x b) (npow_ne hx b) := by
  obtain ⟨p, q, rfl⟩ := cases_diff m
  refine ⟨divide (npow x p) (npow x q) (npow_ne hx q), ?_⟩
  intro a b e
  apply (theorem_252 _ _ _ _).mpr
  rw [theorem_220 (npow x q), ← npow_add, ← npow_add, equal e]

/-- The private extension has a dummy value at undefined inputs. -/
private noncomputable def value (x : Complex N) (m : Integer N) : Complex N := by
  classical
  exact if h : x ≠ 0 then Classical.choose (represents x h m) else 0

/-- Definition 71. The domain excludes zero to a nonpositive power. -/
noncomputable def power (x : Complex N) (m : Integer N) (_ : x ≠ 0 ∨ m > 0) :=
  value x m

private theorem value_zero (m : Integer N) : value 0 m = 0 := by simp [value]

private theorem value_diff {x : Complex N} (hx : x ≠ 0) (a b : N) :
    value x (diff a b) = divide (npow x a) (npow x b) (npow_ne hx b) := by
  rw [value, dif_pos hx]
  exact Classical.choose_spec (represents x hx (diff a b)) a b rfl

private theorem value_nat (x : Complex N) (a : N) : value x (Integer.nat a) = npow x a := by
  by_cases h : x = 0
  · rw [h, value_zero, npow_zero]
  have e : Integer.nat a = diff (a + 1) 1 := by
    apply Integer.ext
    change natReal a = natReal (a + 1) - natReal 1
    rw [natReal_add, Real.add_sub]
  rw [e, value_diff h, div_eq, npow_add]

theorem power_nat (x : Complex N) (a : N) :
    power x (Integer.nat a) (Or.inr (show Integer.nat a > 0 from trivial)) = npow x a :=
  value_nat x a


variable {x y : Complex N} {m n : Integer N}

private theorem value_ne (hx : x ≠ 0) (m : Integer N) : value x m ≠ 0 := by
  obtain ⟨a, b, rfl⟩ := cases_diff m
  rw [value_diff hx]
  exact div_ne (npow_ne hx _) (npow_ne hx _)

theorem theorem_290 (hx : x ≠ 0) (m : Integer N) : power x m (Or.inl hx) ≠ 0 :=
  value_ne hx m

theorem theorem_291 (x : Complex N) : power x 1 (Or.inr (show (1 : Integer N) > 0 from trivial)) = x :=
  (value_nat x 1).trans (npow_one x)

private theorem value_mul (x y : Complex N) (m : Integer N) :
    value (x * y) m = value x m * value y m := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, value_zero, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, value_zero, mul_zero]
  obtain ⟨a, b, rfl⟩ := cases_diff m
  rw [value_diff (mul_ne hx hy), value_diff hx, value_diff hy, theorem_247]
  apply (div_eq _).mpr
  rw [npow_mul, npow_mul, theorem_240]

private theorem mul_domain (hx : x ≠ 0 ∨ m > 0) (hy : y ≠ 0 ∨ m > 0) :
    x * y ≠ 0 ∨ m > 0 := by
  by_cases h : m > 0
  · exact Or.inr h
  · exact Or.inl (mul_ne (hx.resolve_right h) (hy.resolve_right h))

theorem theorem_292 (hx : x ≠ 0 ∨ m > 0) (hy : y ≠ 0 ∨ m > 0) :
    power (x * y) m (mul_domain hx hy) = power x m hx * power y m hy :=
  value_mul x y m

theorem theorem_293 (m : Integer N) : power 1 m (Or.inl one_ne) = 1 := by
  have e := value_mul (1 : Complex N) 1 m
  rw [one_mul] at e
  apply mul_cancel (value_ne one_ne m)
  rw [theorem_222]
  exact e.symm

private theorem value_add (x : Complex N) (m n : Integer N) :
    value x m * value x n = value x (m + n) := by
  by_cases hx : x = 0
  · rw [hx, value_zero, value_zero, value_zero, zero_mul]
  obtain ⟨a, b, rfl⟩ := cases_diff m
  obtain ⟨c, d, rfl⟩ := cases_diff n
  rw [diff_add, value_diff hx, value_diff hx, value_diff hx, theorem_247]
  symm
  apply (div_eq _).mpr
  rw [npow_add x a c, npow_add x b d, theorem_240]

private theorem add_domain (hm : x ≠ 0 ∨ m > 0) (hn : x ≠ 0 ∨ n > 0) :
    x ≠ 0 ∨ m + n > 0 := by
  by_cases h : x ≠ 0
  · exact Or.inl h
  · exact Or.inr (Integer.add_pos (hm.resolve_left h) (hn.resolve_left h))

theorem theorem_294 (hm : x ≠ 0 ∨ m > 0) (hn : x ≠ 0 ∨ n > 0) :
    power x m hm * power x n hn = power x (m + n) (add_domain hm hn) :=
  value_add x m n

private theorem value_sub (hx : x ≠ 0) (m n : Integer N) :
    divide (value x m) (value x n) (value_ne hx n) = value x (m - n) := by
  apply (div_eq _).mpr
  rw [value_add, Integer.sub_add]

theorem theorem_295 (hx : x ≠ 0) (m n : Integer N) :
    divide (power x m (Or.inl hx)) (power x n (Or.inl hx)) (theorem_290 hx n) =
      power x (m - n) (Or.inl hx) := value_sub hx m n

theorem power_zero (hx : x ≠ 0) : power x 0 (Or.inl hx) = 1 := by
  have e : (0 : Integer N) = diff 1 1 := by
    apply Integer.ext
    exact (Real.theorem_179 (natReal (1 : N))).symm
  change value x 0 = 1
  rw [e, value_diff hx, theorem_250]

theorem theorem_296 (hx : x ≠ 0) (m : Integer N) :
    divide 1 (power x m (Or.inl hx)) (theorem_290 hx m) = power x (-m) (Or.inl hx) := by
  have e : (0 : Integer N) - m = -m := Integer.ext (Real.zero_add (-m.val))
  have k := theorem_295 hx 0 m
  rw [power_zero hx, e] at k
  exact k

private theorem value_iter_nat (x : Complex N) (m : Integer N) (a : N) :
    npow (value x m) a = value x (m * Integer.nat a) := by
  apply induct (fun i => npow (value x m) i = value x (m * Integer.nat i))
  · have k : m * Integer.nat 1 = m := Integer.ext (Real.theorem_195 m.val)
    rw [npow_one, k]
  · intro i ih
    have k : m * Integer.nat (i + 1) = m * Integer.nat i + m := by
      apply Integer.ext
      change m.val * natReal (i + 1) = m.val * natReal i + m.val
      rw [natReal_add, Real.theorem_201, show natReal (1 : N) = 1 from rfl, Real.theorem_195]
    rw [← add_one, npow_add, npow_one, ih, value_add, k]

private theorem value_iter (x : Complex N) (m n : Integer N) :
    value (value x m) n = value x (m * n) := by
  by_cases hx : x = 0
  · simp only [hx, value_zero]
  obtain ⟨a, b, rfl⟩ := cases_diff n
  rw [value_diff (value_ne hx m), Integer.mul_diff, ← value_sub hx]
  apply (div_eq _).mpr
  rw [value_iter_nat, value_iter_nat, theorem_240]

private theorem iter_domain (hm : x ≠ 0 ∨ m > 0) (hn : x ≠ 0 ∨ n > 0) :
    power x m hm ≠ 0 ∨ n > 0 :=
  hn.imp (fun h => value_ne h m) id

private theorem product_domain (hm : x ≠ 0 ∨ m > 0) (hn : x ≠ 0 ∨ n > 0) :
    x ≠ 0 ∨ m * n > 0 := by
  by_cases h : x ≠ 0
  · exact Or.inl h
  · exact Or.inr (Integer.mul_pos (hm.resolve_left h) (hn.resolve_left h))

theorem theorem_297 (hm : x ≠ 0 ∨ m > 0) (hn : x ≠ 0 ∨ n > 0) :
    power (power x m hm) n (iter_domain hm hn) = power x (m * n) (product_domain hm hn) :=
  value_iter x m n

/-- The negative branch of Definition 71 agrees with the reciprocal product. -/
theorem power_negative (hx : x ≠ 0) (a : N) :
    power x (-Integer.nat a) (Or.inl hx) = divide 1 (npow x a) (npow_ne hx a) := by
  symm
  apply (div_eq _).mpr
  have h := (div_eq _).mp (theorem_296 hx (Integer.nat a))
  change value x (-Integer.nat a) * value x (Integer.nat a) = 1 at h
  rw [value_nat] at h
  exact h

end Gdax.Complex
