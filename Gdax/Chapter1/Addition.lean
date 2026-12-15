import Gdax.Chapter1.Axioms

/-! # Chapter 1, §2. Addition

For a fixed left argument x, a row is the function of the right argument.
As in Theorems 4 and 28, prove uniqueness by induction on the right
argument and construct the rows by induction on the left.
-/

namespace Gdax.Peano

variable {N : Type} [Peano N]

def Recurs (start : N → N) (step : N → N → N) (op : N → N → N) : Prop :=
  (∀ x, op x 1 = start x) ∧ (∀ x y, op x (succ y) = step x (op x y))

theorem fromRows (start : N → N) (step : N → N → N)
    (rows : ∀ x, ∃ f : N → N, f 1 = start x ∧ ∀ y, f (succ y) = step x (f y)) :
    UniqueSolution (Recurs start step) := by
  let op := fun x => Classical.choose (rows x)
  have spec : Recurs start step op :=
    ⟨fun x => (Classical.choose_spec (rows x)).1,
     fun x => (Classical.choose_spec (rows x)).2⟩
  refine ⟨op, spec, ?_⟩
  intro g hg
  funext x y
  apply induct (fun z => g x z = op x z)
  · rw [hg.1, spec.1]
  · intro z ih
    rw [hg.2, spec.2, ih]

/-- Theorem 4 and Definition 1. -/
theorem theorem_4 : UniqueSolution (Recurs (succ : N → N) (fun _ => succ)) := by
  apply fromRows
  apply induct
  · exact ⟨succ, rfl, fun _ => rfl⟩
  · intro x ih
    obtain ⟨f, h, step⟩ := ih
    exact ⟨fun y => succ (f y), congrArg succ h, fun y => congrArg succ (step y)⟩

noncomputable scoped instance : Add N := ⟨Classical.choose theorem_4⟩

theorem add_one (x : N) : x + 1 = succ x :=
  (Classical.choose_spec theorem_4).1.1 x

theorem add_succ (x y : N) : x + succ y = succ (x + y) :=
  (Classical.choose_spec theorem_4).1.2 x y

theorem theorem_5 (x y z : N) : x + y + z = x + (y + z) := by
  apply induct (fun u => x + y + u = x + (y + u))
  · rw [add_one, add_one, add_succ]
  · intro u ih
    rw [add_succ, add_succ, add_succ, ih]

theorem one_add (x : N) : 1 + x = succ x := by
  apply induct (fun u => 1 + u = succ u)
  · exact add_one _
  · intro u ih
    rw [add_succ, ih]

theorem succ_add (x y : N) : succ x + y = succ (x + y) := by
  rw [← add_one x, theorem_5, one_add, add_succ]

theorem theorem_6 (x y : N) : x + y = y + x := by
  apply induct (fun u => x + u = u + x)
  · rw [add_one, one_add]
  · intro u ih
    rw [add_succ, succ_add, ih]

theorem theorem_7 (x y : N) : y ≠ x + y := by
  apply induct (fun u => u ≠ x + u)
  · rw [add_one]
    exact Ne.symm (succ_ne_one x)
  · intro u ih
    rw [add_succ]
    exact theorem_1 ih

theorem theorem_8 (x : N) {y z : N} (h : y ≠ z) : x + y ≠ x + z := by
  apply induct (fun u => u + y ≠ u + z)
  · rw [one_add, one_add]
    exact theorem_1 h
  · intro u ih
    rw [succ_add, succ_add]
    exact theorem_1 ih

theorem add_cancel {x y z : N} (h : x + y = x + z) : y = z :=
  Classical.byContradiction fun e => theorem_8 x e h

def ExactlyOneOf (a b c : Prop) : Prop :=
  (a ∨ b ∨ c) ∧ (a → ¬b) ∧ (a → ¬c) ∧ (b → ¬c)

theorem no_increment (x : N) : ¬ ∃ u, x = x + u := by
  rintro ⟨u, e⟩
  exact theorem_7 u x (e.trans (theorem_6 x u))

theorem theorem_9 (x y : N) :
    ExactlyOneOf (x = y) (∃ u, x = y + u) (∃ v, y = x + v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply induct (fun z => x = z ∨ (∃ u, x = z + u) ∨ ∃ v, z = x + v)
    · by_cases h : x = 1
      · exact .inl h
      obtain ⟨u, hu, _⟩ := theorem_3 x h
      exact .inr (.inl ⟨u, hu.trans (one_add u).symm⟩)
    · intro z ih
      rcases ih with rfl | ⟨u, hu⟩ | ⟨v, hv⟩
      · exact .inr (.inr ⟨1, (add_one _).symm⟩)
      · by_cases h : u = 1
        · rw [h, add_one] at hu
          exact .inl hu
        obtain ⟨w, hw, _⟩ := theorem_3 u h
        right; left
        exact ⟨w, by rw [hu, hw, add_succ, succ_add]⟩
      · exact .inr (.inr ⟨succ v, by rw [hv, add_succ]⟩)
  · rintro rfl
    exact no_increment _
  · rintro rfl
    exact no_increment _
  · rintro ⟨u, hu⟩ ⟨v, hv⟩
    apply no_increment x
    exact ⟨v + u, hu.trans (by rw [hv, theorem_5])⟩

end Gdax.Peano
