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

end Gdax.Complex
