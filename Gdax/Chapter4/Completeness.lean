import Gdax.Chapter4.Multiplication

/-! # Chapter 4, §5. Dedekind's fundamental theorem -/

namespace Gdax.Real
open Cut

variable {N : Type} [Peano N] {x y : Real N}

theorem dense (h : x < y) : ∃ t, x < t ∧ t < y := by
  obtain ⟨a, e⟩ := (theorem_169 _).1.mp ((sub_pos y x).mpr h)
  obtain ⟨q, hq⟩ := a.inhabited
  let d := pos (principal q)
  have hd : d < y - x := by rw [e]; exact (theorem_158 a q).1.mp hq
  refine ⟨d + x, ?_, ?_⟩
  · have k := add_lt (show (0 : Real N) < d from trivial) x
    rw [zero_add] at k
    exact k
  · simpa using add_lt hd x

/-- The complementary class is represented by ¬L. Either class may
contain the boundary point itself. -/
def Boundary (L : Real N → Prop) (s : Real N) : Prop :=
  (∀ x, x < s → L x) ∧ (∀ x, s < x → ¬ L x)

private theorem unique_boundary {L : Real N → Prop} (a : Boundary L x)
    (b : Boundary L y) : x = y := by
  rcases (theorem_167 x y).1 with e | g | l
  · exact e
  · obtain ⟨t, k, h⟩ := dense g
    exact False.elim (b.2 t k (a.1 t h))
  · obtain ⟨t, k, h⟩ := dense l
    exact False.elim (a.2 t k (b.1 t h))

/-- When 1 belongs to the lower class, take the union of all its positive cuts. -/
private theorem positive_boundary (L : Real N → Prop) (base : L 1)
    (upper : ∃ u, ¬ L u) (sep : ∀ a b, L a → ¬ L b → a < b) :
    ∃ s, Boundary L s := by
  obtain ⟨u, hu⟩ := upper
  have up := theorem_171 (show (0 : Real N) < 1 from trivial) (sep 1 u base hu)
  obtain ⟨b, rfl⟩ := (theorem_169 u).1.mp up
  let c : Cut N := {
    lower := fun q => ∃ a : Cut N, L (pos a) ∧ a.lower q
    inhabited := by
      obtain ⟨q, h⟩ := (1 : Cut N).inhabited
      exact ⟨q, 1, base, h⟩
    proper := by
      obtain ⟨q, h⟩ := b.proper
      refine ⟨q, ?_⟩
      rintro ⟨a, ha, hq⟩
      exact h (subset (show a < b from sep _ _ ha hu) hq)
    down := by
      rintro x y ⟨a, ha, hq⟩ k
      exact ⟨a, ha, a.down hq k⟩
    raise := by
      rintro x ⟨a, ha, hq⟩
      obtain ⟨y, hy, l⟩ := a.raise hq
      exact ⟨y, ⟨a, ha, hy⟩, l⟩ }
  refine ⟨pos c, ?_, ?_⟩
  · intro x h
    apply Classical.byContradiction
    intro nx
    have xp := theorem_171 (show (0 : Real N) < 1 from trivial) (sep _ _ base nx)
    obtain ⟨a, rfl⟩ := (theorem_169 _).1.mp xp
    obtain ⟨q, nq, d, hd, hq⟩ := (show a < c from h)
    exact nq (subset (show d < a from sep _ _ hd nx) hq)
  · intro x h hx
    obtain ⟨a, rfl⟩ := (theorem_169 _).1.mp
      (theorem_171 (show (0 : Real N) < pos c from trivial) h)
    obtain ⟨q, nq, hq⟩ := (show c < a from h)
    exact nq ⟨a, hx, hq⟩

/-- Translate the partition so that its lower class contains 1, construct
its boundary, then translate back. -/
theorem theorem_205 (L : Real N → Prop) (lower : ∃ a, L a) (upper : ∃ b, ¬ L b)
    (sep : ∀ a b, L a → ¬ L b → a < b) : Peano.UniqueSolution (Boundary L) := by
  obtain ⟨a, ha⟩ := lower
  obtain ⟨b, hb⟩ := upper
  let d := a - 1
  let M := fun x => L (x + d)
  have base : M 1 := by
    change L (1 + (a - 1))
    rw [(theorem_187 a 1).1]
    exact ha
  have top : ¬ M (b - d) := by
    change ¬ L (b - d + d)
    rw [sub_add]
    exact hb
  obtain ⟨s, hs⟩ := positive_boundary M base ⟨_, top⟩
    (fun x y hx hy => (theorem_188 x y d).2.2.mp (sep _ _ hx hy))
  have bound : Boundary L (s + d) := by
    constructor
    · intro x h
      have k := hs.1 (x - d) ((theorem_188 _ _ d).2.2.mp (by rw [sub_add]; exact h))
      change L (x - d + d) at k
      simpa using k
    · intro x h
      have k := hs.2 (x - d) ((theorem_188 _ _ d).2.2.mp (by rw [sub_add]; exact h))
      change ¬ L (x - d + d) at k
      simpa using k
  exact ⟨_, bound, fun _ h => unique_boundary h bound⟩

end Gdax.Real
