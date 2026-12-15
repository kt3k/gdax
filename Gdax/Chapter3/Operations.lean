import Gdax.Chapter3.Order

/-! Common construction for §§3–4. Sums and products of lower numbers
form a cut. The same argument for solving A ∘ V = B gives both a
positive difference and a quotient. -/

namespace Gdax.Cut
open QPos

variable {N : Type} [Peano N]

structure Operation (N : Type) [Peano N] where
  op : QPos N → QPos N → QPos N
  comm : ∀ x y, op x y = op y x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  mono : ∀ {x y}, x < y → ∀ z, op x z < op y z
  split : ∀ {x y z}, z < op x y → ∃ a b, a < x ∧ b < y ∧ z = op a b
  extend : ∀ {a v z}, op a v < z → ∃ w, op a w = z

namespace Operation
variable (f : Operation N) {A B C D : Cut N} {x y z : QPos N}

theorem right (h : x < y) (a : QPos N) : f.op a x < f.op a y := by
  rw [f.comm a x, f.comm a y]
  exact f.mono h a

theorem both {u v : QPos N} (h : x < y) (k : u < v) : f.op x u < f.op y v :=
  theorem_86 (f.mono h u) (f.right k y)

theorem cancel (h : f.op z x < f.op z y) : x < y := by
  rcases (theorem_81 x y).1 with e | g | l
  · rw [e] at h
    exact False.elim (QPos.irrefl _ h)
  · exact False.elim (QPos.irrefl _ (theorem_86 h (f.right g z)))
  · exact l

def image (A B : Cut N) (z : QPos N) : Prop :=
  ∃ x y, A.lower x ∧ B.lower y ∧ z = f.op x y

theorem upper (a : ¬ A.lower x) (b : ¬ B.lower y) : ¬ f.image A B (f.op x y) := by
  rintro ⟨u, v, ha, hb, e⟩
  have h := f.both (separate ha a) (separate hb b)
  exact QPos.irrefl _ (e ▸ h)

def lift (A B : Cut N) : Cut N where
  lower := f.image A B
  inhabited := by
    obtain ⟨x, a⟩ := A.inhabited
    obtain ⟨y, b⟩ := B.inhabited
    exact ⟨_, x, y, a, b, rfl⟩
  proper := by
    obtain ⟨x, a⟩ := A.proper
    obtain ⟨y, b⟩ := B.proper
    exact ⟨_, f.upper a b⟩
  down := by
    rintro z _ ⟨x, y, a, b, rfl⟩ h
    obtain ⟨u, v, l, r, e⟩ := f.split h
    exact ⟨u, v, A.down a l, B.down b r, e⟩
  raise := by
    rintro _ ⟨x, y, a, b, rfl⟩
    obtain ⟨u, hu, l⟩ := A.raise a
    exact ⟨_, ⟨u, y, hu, b, rfl⟩, f.mono l y⟩

theorem spec (A B : Cut N) : (f.lift A B).lower = f.image A B ∧
    ∀ x y, ¬ A.lower x → ¬ B.lower y → ¬ (f.lift A B).lower (f.op x y) :=
  ⟨rfl, fun _ _ a b => f.upper a b⟩

theorem lift_comm (A B : Cut N) : f.lift A B = f.lift B A := by
  apply ext
  intro z
  constructor <;> rintro ⟨x, y, a, b, rfl⟩ <;> exact ⟨y, x, b, a, f.comm x y⟩

theorem lift_assoc (A B C : Cut N) : f.lift (f.lift A B) C = f.lift A (f.lift B C) := by
  apply ext
  intro t
  constructor
  · rintro ⟨_, z, ⟨x, y, a, b, rfl⟩, c, rfl⟩
    exact ⟨x, _, a, ⟨y, z, b, c, rfl⟩, f.assoc x y z⟩
  · rintro ⟨x, _, a, ⟨y, z, b, c, rfl⟩, rfl⟩
    exact ⟨_, z, ⟨x, y, a, b, rfl⟩, c, (f.assoc x y z).symm⟩

/-- A lower and upper number can be chosen close enough that applying
the operation to them preserves a prescribed strict inequality. -/
def Gap : Prop := ∀ (C : Cut N) {x y : QPos N}, x < y →
  ∃ a b, C.lower a ∧ ¬ C.lower b ∧ f.op x b < f.op y a

variable {f} (gap : f.Gap)
include gap

theorem strict (h : A < B) (C : Cut N) : f.lift A C < f.lift B C := by
  obtain ⟨x, na, bx⟩ := h
  obtain ⟨y, by', l⟩ := B.raise bx
  obtain ⟨a, b, ha, hb, k⟩ := gap C l
  exact ⟨_, f.upper na hb, (f.lift B C).down ⟨y, a, by', ha, rfl⟩ k⟩

theorem strict_right (h : A < B) (C : Cut N) : f.lift C A < f.lift C B := by
  rw [f.lift_comm C A, f.lift_comm C B]
  exact strict gap h C

theorem compare (A B C : Cut N) :
    (f.lift A C > f.lift B C ↔ A > B) ∧ (f.lift A C = f.lift B C ↔ A = B) ∧
    (f.lift A C < f.lift B C ↔ A < B) := by
  have back {X Y} (h : f.lift X C < f.lift Y C) : X < Y := by
    rcases (theorem_123 X Y).1 with e | g | l
    · rw [e] at h
      exact False.elim (irrefl _ h)
    · exact False.elim (irrefl _ (theorem_126 h (strict gap g C)))
    · exact l
  refine ⟨⟨back, fun h => strict gap h C⟩, ⟨?_, fun e => e ▸ rfl⟩,
    ⟨back, fun h => strict gap h C⟩⟩
  intro e
  rcases (theorem_123 A B).1 with q | g | l
  · exact q
  · exact False.elim ((theorem_123 _ _).2.1 e (strict gap g C))
  · exact False.elim ((theorem_123 _ _).2.2.1 e (strict gap l C))

theorem strict_both (h : A > B) (k : C > D) : f.lift A C > f.lift B D :=
  theorem_126 (strict gap h D) (strict_right gap k A)

theorem mixed (h : (A ≥ B ∧ C > D) ∨ (A > B ∧ C ≥ D)) : f.lift A C > f.lift B D := by
  rcases h with ⟨l | rfl, r⟩ | ⟨l, r | rfl⟩
  · exact strict_both gap l r
  · exact strict_right gap r _
  · exact strict_both gap l r
  · exact strict gap l _

theorem weak (h : A ≥ B) (k : C ≥ D) : f.lift A C ≥ f.lift B D := by
  rcases h with l | rfl
  · exact Or.inl (mixed gap (.inr ⟨l, k⟩))
  rcases k with r | rfl
  · exact Or.inl (strict_right gap r _)
  · exact Or.inr rfl

/-- V consists of v for which some upper number b of A gives b ∘ v in B.
The cofinality hypothesis handles the restriction on positive subtraction. -/
theorem solve (A B : Cut N)
    (cofinal : ∀ x, B.lower x → ∃ y, x ≤ y ∧ B.lower y ∧
      ∀ a, A.lower a → ∃ v, f.op a v = y) :
    Peano.UniqueSolution (fun V => f.lift A V = B) := by
  let P := fun v => ∃ b, ¬ A.lower b ∧ B.lower (f.op b v)
  have cover (x) (hx : B.lower x) :
      ∃ a v, A.lower a ∧ P v ∧ x ≤ f.op a v := by
    obtain ⟨y, xy, hy, sol⟩ := cofinal x hx
    obtain ⟨z, hz, yz⟩ := B.raise hy
    obtain ⟨a, b, ha, hb, h⟩ := gap A yz
    obtain ⟨v, hv⟩ := sol a ha
    rw [← hv, f.assoc, f.comm v b, f.comm z a] at h
    exact ⟨a, v, ha, ⟨b, hb, B.down hz (f.cancel h)⟩, hv.symm ▸ xy⟩
  let V : Cut N := {
    lower := P
    inhabited := by
      obtain ⟨x, hx⟩ := B.inhabited
      obtain ⟨_, v, _, p, _⟩ := cover x hx
      exact ⟨v, p⟩
    proper := by
      obtain ⟨a, ha⟩ := A.inhabited
      obtain ⟨b, hb⟩ := B.proper
      obtain ⟨x, hx⟩ := B.inhabited
      obtain ⟨_, v, _, ⟨c, hc, hcv⟩, _⟩ := cover x hx
      obtain ⟨w, hw⟩ := f.extend (theorem_86 (f.mono (separate ha hc) v) (separate hcv hb))
      refine ⟨w, ?_⟩
      rintro ⟨d, hd, hwd⟩
      exact hb (hw ▸ B.down hwd (f.mono (separate ha hd) w))
    down := by
      rintro u v ⟨b, hb, hv⟩ l
      exact ⟨b, hb, B.down hv (f.right l b)⟩
    raise := by
      rintro u ⟨b, hb, hu⟩
      obtain ⟨z, hz, l⟩ := B.raise hu
      obtain ⟨v, rfl⟩ := f.extend l
      exact ⟨v, ⟨b, hb, hz⟩, f.cancel l⟩ }
  have eq : f.lift A V = B := by
    apply ext
    intro x
    constructor
    · rintro ⟨a, v, ha, ⟨b, hb, hv⟩, rfl⟩
      exact B.down hv (f.mono (separate ha hb) v)
    · intro hx
      obtain ⟨a, v, ha, hv, l⟩ := cover x hx
      exact down_le (A := f.lift A V) ⟨a, v, ha, hv, rfl⟩ l
  refine ⟨V, eq, ?_⟩
  intro W hw
  apply (compare gap W V A).2.1.mp
  rw [f.lift_comm W A, f.lift_comm V A, hw, eq]

end Operation
end Gdax.Cut
