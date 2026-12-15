import Gdax.Chapter3.Operations

/-! # Chapter 3, §3. Addition of cuts -/

namespace Gdax.Cut
open QPos
open scoped Peano

variable {N : Type} [Peano N] {A B C D : Cut N}

/-- Scale both summands by z/(x+y) to split a smaller rational z. -/
noncomputable def sum : Operation N where
  op := (· + ·)
  comm := theorem_92
  assoc := theorem_93
  mono := fun h z => theorem_95 h z
  split := by
    intro x y z h
    let r := z / (x + y)
    have e : (x + y) * r = z := mul_div _ _
    have lt : r < 1 := cancel_mul (a := x + y) (by rw [e, mul_one]; exact h)
    have shrink (a) : r * a < a :=
      (theorem_102 r a) ▸ (show a * r < a by
        have k := mul_right lt a
        rw [mul_one] at k
        exact k)
    exact ⟨r * x, r * y, shrink x, shrink y, by rw [← theorem_104, theorem_102, e]⟩
  extend := by
    intro a v z h
    obtain ⟨w, hw, _⟩ := theorem_101 (theorem_86 (theorem_94 a v) h)
    exact ⟨w, hw⟩

/-- Definition 34. -/
noncomputable instance : Add (Cut N) := ⟨sum.lift⟩

theorem theorem_129 (A B : Cut N) : (A + B).lower = sum.image A B ∧
    ∀ x y, ¬ A.lower x → ¬ B.lower y → ¬ (A + B).lower (x + y) := sum.spec A B

theorem theorem_130 (A B : Cut N) : A + B = B + A := sum.lift_comm A B
theorem theorem_131 (A B C : Cut N) : A + B + C = A + (B + C) := sum.lift_assoc A B C

/-- Start at any lower number s. If no step of length d crosses the
boundary, induction keeps every s + nd below the cut. -/
theorem crossing (A : Cut N) (d s : QPos N) (hs : A.lower s) :
    ∃ x, s ≤ x ∧ A.lower x ∧ ¬ A.lower (x + d) := by
  apply Classical.byContradiction
  intro nope
  have step (x) (l : s ≤ x) (a : A.lower x) : A.lower (x + d) :=
    Classical.byContradiction fun b => nope ⟨x, l, a, b⟩
  have all : ∀ n : N, A.lower (s + embed n * d) := by
    apply Peano.induct
    · rw [QPos.one_mul]
      exact step s (Or.inr rfl) hs
    · intro n ih
      rw [← Peano.add_one, ← (theorem_112 n 1).1, theorem_102, theorem_104,
          theorem_102 d (embed n), theorem_102 d (embed 1), QPos.one_mul, ← theorem_93]
      exact step _ (Or.inl (theorem_94 _ _)) ih
  obtain ⟨y, hy⟩ := A.proper
  obtain ⟨n, hn⟩ := theorem_115 d y
  have k := all n
  rw [theorem_92] at k
  exact hy (A.down k (theorem_86 hn (theorem_94 _ s)))

theorem theorem_132 (A : Cut N) (d : QPos N) :
    ∃ x, A.lower x ∧ ¬ A.lower (x + d) := by
  obtain ⟨s, hs⟩ := A.inhabited
  obtain ⟨x, _, a, b⟩ := crossing A d s hs
  exact ⟨x, a, b⟩

theorem theorem_133 (A B : Cut N) : A + B > A := by
  obtain ⟨d, hd⟩ := B.inhabited
  obtain ⟨x, a, b⟩ := theorem_132 A d
  exact ⟨_, b, x, d, a, hd, rfl⟩

theorem sum_gap : (sum (N := N)).Gap := by
  intro C x y h
  obtain ⟨z, l, r⟩ := theorem_91 h
  obtain ⟨d, hd, _⟩ := theorem_101 l
  obtain ⟨a, ha, hb⟩ := theorem_132 C d
  refine ⟨a, a + d, ha, hb, ?_⟩
  change x + (a + d) < y + a
  rw [theorem_92 a d, ← theorem_93, hd]
  exact theorem_95 r a

theorem theorem_134 (h : A > B) (C : Cut N) : A + C > B + C :=
  Operation.strict sum_gap h C

theorem theorem_135 (A B C : Cut N) : (A > B → A + C > B + C) ∧
    (A = B → A + C = B + C) ∧ (A < B → A + C < B + C) :=
  ⟨fun h => theorem_134 h C, fun h => congrArg (· + C) h, fun h => theorem_134 h C⟩

theorem theorem_136 (A B C : Cut N) : (A + C > B + C → A > B) ∧
    (A + C = B + C → A = B) ∧ (A + C < B + C → A < B) :=
  let h := Operation.compare sum_gap A B C
  ⟨h.1.mp, h.2.1.mp, h.2.2.mp⟩

theorem theorem_137 (h : A > B) (k : C > D) : A + C > B + D :=
  Operation.strict_both sum_gap h k

theorem theorem_138 (h : (A ≥ B ∧ C > D) ∨ (A > B ∧ C ≥ D)) : A + C > B + D :=
  Operation.mixed sum_gap h

theorem theorem_139 (h : A ≥ B) (k : C ≥ D) : A + C ≥ B + D :=
  Operation.weak sum_gap h k

theorem theorem_140 (h : A > B) : Peano.UniqueSolution (fun V => B + V = A) := by
  apply Operation.solve sum_gap
  intro x hx
  obtain ⟨t, bt, at'⟩ := h
  rcases QPos.total x t with l | l
  · exact ⟨t, l, at', fun _ a => ⟨_, difference_spec (separate a bt)⟩⟩
  · exact ⟨x, Or.inr rfl, hx, fun _ a =>
      ⟨_, difference_spec (theorem_87 (.inr ⟨separate a bt, l⟩))⟩⟩

/-- Definition 35. -/
noncomputable def difference (h : A > B) : Cut N := Classical.choose (theorem_140 h)

theorem difference_spec (h : A > B) : B + difference h = A :=
  (Classical.choose_spec (theorem_140 h)).1

end Gdax.Cut
