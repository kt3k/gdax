import Gdax.Chapter5.Exponents

/-! # Chapter 5, §10. Embedding the real numbers -/

namespace Gdax.Complex

variable {N : Type} [Peano N]

theorem ofReal_ne {b : Real N} (hb : b ≠ 0) : ofReal b ≠ 0 :=
  fun e => hb (congrArg re e)

theorem theorem_298 (a b : Real N) :
    ofReal (a + b) = ofReal a + ofReal b ∧
    ofReal (a - b) = ofReal a - ofReal b ∧
    ofReal (a * b) = ofReal a * ofReal b ∧
    (∀ hb : b ≠ 0, ofReal (Real.divide a b hb) = divide (ofReal a) (ofReal b) (ofReal_ne hb)) ∧
    ofReal (-a) = -ofReal a ∧ abs (ofReal a) = Real.abs a := by
  refine ⟨ofReal_add a b, ?_, ofReal_mul a b, ?_, rfl, ?_⟩
  · ext <;> simp [ofReal, Real.sub_def]
  · intro hb
    symm
    apply (div_eq _).mpr
    rw [← ofReal_mul, Real.theorem_194, Real.divide_spec]
  · apply sq_unique (abs_nonneg _) (Real.theorem_170 _)
    rw [abs_sq, real_abs_sq]
    simp [normSq, ofReal]

/-- Definition 72. Identify the embedded copies by their real coordinates. -/
def IsReal (x : Complex N) := ∃ a, x = ofReal a
def Integral (x : Complex N) := ∃ a, Real.Integral a ∧ x = ofReal a
def Rational (x : Complex N) := ∃ a, Real.Rational a ∧ x = ofReal a
def Irrational (x : Complex N) := ∃ a, Real.Irrational a ∧ x = ofReal a

def natural (n : N) : {x : Complex N // ∃ a : N, natComplex a = x} :=
  ⟨natComplex n, n, rfl⟩

open scoped Peano in
theorem theorem_299 :
    ∃ p : Peano {x : Complex N // ∃ a : N, natComplex a = x},
      p.one = natural (1 : N) ∧ ∀ n : N, p.succ (natural n) = natural (Peano.succ n) := by
  apply peanoImage natural
  · exact fun e => nat_inj (congrArg Subtype.val e)
  · intro x
    obtain ⟨a, ha⟩ := x.property
    exact ⟨a, Subtype.ext ha⟩

/-- Definition 73. The imaginary unit. -/
def i : Complex N := ⟨0,1⟩

theorem theorem_300 : (i : Complex N) * i = -1 := by
  ext <;> simp [i, Real.sub_def]

theorem coordinates (a b : Real N) : ofReal a + ofReal b * i = mk a b := by
  ext <;> simp [ofReal, i, Real.sub_def]

theorem theorem_301 (x : Complex N) :
    Peano.UniqueSolution (fun p : Real N × Real N => x = ofReal p.1 + ofReal p.2 * i) := by
  refine ⟨(x.re, x.im), (coordinates _ _).symm, ?_⟩
  rintro ⟨a,b⟩ h
  change x = ofReal a + ofReal b * i at h
  rw [coordinates] at h
  rw [h]

end Gdax.Complex
