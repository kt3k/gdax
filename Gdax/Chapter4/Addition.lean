import Gdax.Chapter4.Order

/-! # Chapter 4, §3. Addition and subtraction -/

namespace Gdax
namespace Cut
variable {N : Type} [Peano N]

instance : Std.Commutative (α := Cut N) (· + ·) := ⟨theorem_130⟩
instance : Std.Associative (α := Cut N) (· + ·) := ⟨theorem_131⟩
instance : Std.Commutative (α := Cut N) (· * ·) := ⟨theorem_142⟩
instance : Std.Associative (α := Cut N) (· * ·) := ⟨theorem_143⟩
end Cut

namespace Real
open Cut

variable {N : Type} [Peano N] {x y z u : Real N}

/-- Signed difference of two positive numbers. -/
noncomputable def balance (a b : Cut N) : Real N := by
  classical
  exact if h : a > b then pos (difference h)
    else if k : b > a then neg (difference k) else zero

theorem bal_zero (a : Cut N) : balance a a = 0 := by
  simp [balance, show ¬a > a from Cut.irrefl a]
  <;> rfl

theorem bal_pos (a b : Cut N) : balance (a + b) a = pos b := by
  have h := theorem_133 a b
  rw [balance, dif_pos h]
  exact congrArg pos ((Classical.choose_spec (theorem_140 h)).2 b rfl).symm

theorem bal_neg (a b : Cut N) : balance a (a + b) = neg b := by
  have h := theorem_133 a b
  rw [balance, dif_neg ((theorem_123 _ _).2.2.2 h), dif_pos h]
  exact congrArg neg ((Classical.choose_spec (theorem_140 h)).2 b rfl).symm

/-- A convenient form of trichotomy for signed differences. -/
theorem split (a b : Cut N) :
    a = b ∨ (∃ t, a = b + t) ∨ (∃ t, b = a + t) := by
  rcases (theorem_123 a b).1 with e | g | l
  · exact .inl e
  · exact .inr (.inl ⟨_, (difference_spec g).symm⟩)
  · exact .inr (.inr ⟨_, (difference_spec l).symm⟩)

/-- Definition 52. -/
noncomputable def add : Real N → Real N → Real N
  | zero, y => y
  | x, zero => x
  | pos a, pos b => pos (a + b)
  | neg a, neg b => neg (a + b)
  | pos a, neg b | neg b, pos a => balance a b

noncomputable instance : Add (Real N) := ⟨add⟩

theorem theorem_175 (x y : Real N) : x + y = y + x := by
  change add x y = add y x
  cases x <;> cases y <;> simp [add, theorem_130]

@[simp] theorem add_zero (x : Real N) : x + 0 = x := by cases x <;> rfl
@[simp] theorem zero_add (x : Real N) : 0 + x = x := by cases x <;> rfl

/-- Definition 53. -/
def opposite : Real N → Real N
  | pos a => neg a
  | neg a => pos a
  | zero => zero

instance : Neg (Real N) := ⟨opposite⟩

theorem theorem_176 (x : Real N) :
    (x > 0 → -x < 0) ∧ (x = 0 → -x = 0) ∧ (x < 0 → -x > 0) := by
  change (lt zero x → lt (opposite x) zero) ∧ (x = zero → opposite x = zero) ∧
    (lt x zero → lt zero (opposite x))
  cases x <;> simp [lt, opposite]

@[simp] theorem theorem_177 (x : Real N) : - -x = x := by cases x <;> rfl
@[simp] theorem theorem_178 (x : Real N) : abs (-x) = abs x := by cases x <;> rfl
@[simp] theorem neg_zero : -(0 : Real N) = 0 := rfl

@[simp] theorem theorem_179 (x : Real N) : x + -x = 0 := by
  cases x with
  | zero => rfl
  | pos a | neg a => exact bal_zero a

theorem bal_swap (a b : Cut N) : -balance a b = balance b a := by
  rcases split a b with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [bal_zero, neg_zero]
  · rw [bal_pos, bal_neg]; rfl
  · rw [bal_neg, bal_pos]; rfl

theorem theorem_180 (x y : Real N) : -(x + y) = -x + -y := by
  cases x <;> cases y <;> first | rfl | exact bal_swap _ _

/-- Definition 54. -/
noncomputable instance : Sub (Real N) := ⟨fun x y => x + -y⟩

theorem sub_def (x y : Real N) : x - y = x + -y := rfl

theorem theorem_181 (x y : Real N) : -(x - y) = y - x := by
  rw [sub_def, theorem_180, theorem_177, theorem_175, sub_def]

private theorem bal_gt (a b : Cut N) : balance a b > 0 ↔ a > b := by
  rcases split a b with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [bal_zero]
    exact iff_of_false (irrefl _) (Cut.irrefl _)
  · rw [bal_pos]
    exact iff_of_true trivial (theorem_133 _ _)
  · rw [bal_neg]
    exact iff_of_false id ((theorem_123 _ _).2.2.2 (theorem_133 _ _))

theorem sub_pos (x y : Real N) : x - y > 0 ↔ x > y := by
  cases x <;> cases y <;> first | exact bal_gt _ _ | exact Iff.rfl

theorem theorem_182 (x y : Real N) :
    (x - y > 0 ↔ x > y) ∧ (x - y = 0 ↔ x = y) ∧ (x - y < 0 ↔ x < y) := by
  have l : x - y < 0 ↔ x < y := by
    change x - y < 0 ↔ y > x
    rw [← sub_pos y x, ← theorem_181 x y]
    exact ⟨(theorem_176 _).2.2, fun h => by simpa using (theorem_176 _).1 h⟩
  refine ⟨sub_pos x y, ⟨?_, ?_⟩, l⟩
  · intro h
    rcases (theorem_167 x y).1 with e | g | k
    · exact e
    · exact False.elim ((theorem_167 _ _).2.1 h ((sub_pos _ _).mpr g))
    · exact False.elim ((theorem_167 _ _).2.2.1 h (l.mpr k))
  · rintro rfl; exact theorem_179 _

theorem theorem_183 (x y : Real N) :
    (x > y → -x < -y) ∧ (x = y → -x = -y) ∧ (x < y → -x > -y) := by
  have rev (a b : Real N) (h : a < b) : -b < -a := by
    apply (sub_pos _ _).mp
    rw [sub_def, theorem_177, theorem_175]
    exact (sub_pos _ _).mpr h
  exact ⟨rev y x, congrArg Neg.neg, rev x y⟩

theorem theorem_184 (x : Real N) : ∃ a b : Cut N, x = pos a - pos b := by
  cases x with
  | zero => exact ⟨1, 1, (bal_zero _).symm⟩
  | pos a => exact ⟨1 + a, 1, (bal_pos _ _).symm⟩
  | neg a => exact ⟨1, 1 + a, (bal_neg _ _).symm⟩

theorem shift (a b c : Cut N) : balance (a + c) (b + c) = balance a b := by
  rcases split a b with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [bal_zero, bal_zero]
  · rw [show b + t + c = b + c + t by ac_rfl, bal_pos, bal_pos]
  · rw [show a + t + c = a + c + t by ac_rfl, bal_neg, bal_neg]

private theorem plus_pos (a b c : Cut N) :
    balance a b + pos c = balance (a + c) b := by
  rcases split a b with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [bal_zero, zero_add, bal_pos]
  · rw [bal_pos, theorem_131, bal_pos]; rfl
  · rw [bal_neg, theorem_130 a c, theorem_130 a t, shift]; rfl

theorem bal_add (a b c d : Cut N) :
    balance a b + balance c d = balance (a + c) (b + d) := by
  rcases split c d with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [bal_zero, add_zero, shift]
  · rw [bal_pos, plus_pos, show a + (d + t) = a + t + d by ac_rfl, shift]
  · rw [bal_neg, show b + (c + t) = b + t + c by ac_rfl, shift]
    have h := congrArg Neg.neg (plus_pos b a t)
    rw [theorem_180, bal_swap, bal_swap] at h
    exact h

theorem theorem_185 {a b c d : Cut N} (h : x = pos a - pos b) (k : y = pos c - pos d) :
    x + y = pos (a + c) - pos (b + d) := by
  rw [h, k]
  exact bal_add a b c d

theorem theorem_186 (x y z : Real N) : x + y + z = x + (y + z) := by
  obtain ⟨a, b, hx⟩ := theorem_184 x
  obtain ⟨c, d, hy⟩ := theorem_184 y
  obtain ⟨e, f, hz⟩ := theorem_184 z
  rw [theorem_185 (theorem_185 hx hy) hz, theorem_185 hx (theorem_185 hy hz),
      theorem_131, theorem_131 b]

instance : Std.Commutative (α := Real N) (· + ·) := ⟨theorem_175⟩
instance : Std.Associative (α := Real N) (· + ·) := ⟨theorem_186⟩

@[simp] theorem sub_add (x y : Real N) : x - y + y = x := by
  rw [sub_def, theorem_186, theorem_175 (-y), theorem_179, add_zero]

@[simp] theorem add_sub (x y : Real N) : x + y - y = x := by
  rw [sub_def, theorem_186, theorem_179, add_zero]

theorem theorem_187 (x y : Real N) : y + (x - y) = x ∧ Peano.UniqueSolution (fun u => y + u = x) := by
  have h : y + (x - y) = x := by rw [theorem_175, sub_add]
  refine ⟨h, _, h, ?_⟩
  intro u e
  rw [← e, theorem_175, add_sub]

theorem sub_shift (x y z : Real N) : (x + z) - (y + z) = x - y := by
  rw [sub_def, theorem_180, show x + z + (-y + -z) = x + -y + (z + -z) by ac_rfl,
    theorem_179, add_zero, sub_def]

theorem theorem_188 (x y z : Real N) :
    (x + z > y + z ↔ x > y) ∧ (x + z = y + z ↔ x = y) ∧ (x + z < y + z ↔ x < y) := by
  have h := theorem_182 (x + z) (y + z)
  rw [sub_shift] at h
  have k := theorem_182 x y
  exact ⟨h.1.symm.trans k.1, h.2.1.symm.trans k.2.1, h.2.2.symm.trans k.2.2⟩

theorem add_lt (h : x < y) (z : Real N) : x + z < y + z := (theorem_188 x y z).2.2.mpr h

theorem theorem_189 (h : x > y) (k : z > u) : x + z > y + u := by
  apply theorem_171 (add_lt h u)
  rw [theorem_175 x u, theorem_175 x z]
  exact add_lt k x

theorem theorem_190 (h : (x ≥ y ∧ z > u) ∨ (x > y ∧ z ≥ u)) : x + z > y + u := by
  rcases h with ⟨l | rfl, r⟩ | ⟨l, r | rfl⟩
  · exact theorem_189 l r
  · rw [theorem_175 _ z, theorem_175 _ u]
    exact add_lt r _
  · exact theorem_189 l r
  · exact add_lt l _

theorem theorem_191 (h : x ≥ y) (k : z ≥ u) : x + z ≥ y + u := by
  rcases h with h | rfl
  · exact Or.inl (theorem_190 (.inr ⟨h, k⟩))
  rcases k with k | rfl
  · exact Or.inl (theorem_190 (.inl ⟨Or.inr rfl, k⟩))
  · exact Or.inr rfl

end Real
end Gdax
