 import Init

/-!
# A constructive length proof of uncountability

Checked with Lean 4.32.1, 4.33.1, 4.34.1, 4.35.0 and 4.36.0.
Run `lean ConstructiveLength.lean`.

The first part develops length for countable presentations of open sets inside
[0,1]. A presentation is a sequence of finite lists of intervals with dyadic
rational endpoints. It includes data controlling the tail. The two generic
results are `unionLength_le_sum` and `pointwise_cover_length_one`. The second
allows an unrestricted finite initial family. Neither result assumes a
cardinality theorem.

The application uses the open balls of Brian Burns's argument, with ε = 1/4.
A sequence of real inputs is given by a joint sequence of regular names. Equality
is equality of the represented values. The witness is a computable nested
interval name. The principal conclusions are `no_enumeration_by_length` and
`uncountable_unit_interval`. The final commands display their axiom dependencies:
on each of the versions above, `propext` and `Quot.sound` only.

References:
  Brian Burns, “A cute proof that the reals are uncountable”
  https://bburns.com/writing/uncountability-of-reals/
  Troelstra and van Dalen, Constructivism in Mathematics I, VI.4.9–4.10
  Bauer and Hanson, “The Countable Reals”, https://arxiv.org/abs/2404.01256v4
-/

namespace ConstructiveLength

/-! ## Real names and extensional equality -/

/-- The interval at level n is [lo n, lo n + 2] / 4^n.
    The two inequalities express containment in the preceding interval. -/
structure RealName where
  lo : Nat → Int
  nestedL : ∀ n, 4 * lo n ≤ lo (n+1)
  nestedR : ∀ n, lo (n+1) ≤ 4 * lo n + 6

namespace RealName

/-- Overlap at every precision is equality of the represented reals. -/
def Same (x y : RealName) : Prop :=
  ∀ n, x.lo n ≤ y.lo n + 2 ∧ y.lo n ≤ x.lo n + 2

/-- Strict separation at an explicit precision is real apartness. -/
def Apart (x y : RealName) : Prop :=
  ∃ n, x.lo n + 2 < y.lo n ∨ y.lo n + 2 < x.lo n

theorem same_refl (x : RealName) : x.Same x := by
  intro n
  constructor <;> omega

theorem same_symm {x y : RealName} (h : x.Same y) : y.Same x := by
  intro n
  exact ⟨(h n).2, (h n).1⟩

theorem same_trans {x y z : RealName} (h : x.Same y) (k : y.Same z) :
    x.Same z := by
  intro n
  obtain ⟨h₁, h₂⟩ := h (n+1)
  obtain ⟨k₁, k₂⟩ := k (n+1)
  have xl := x.nestedL n
  have xr := x.nestedR n
  have zl := z.nestedL n
  have zr := z.nestedR n
  constructor <;> omega

instance : Setoid RealName where
  r := Same
  iseqv := ⟨same_refl, @same_symm, @same_trans⟩

theorem apart_not_same {x y : RealName} (h : x.Apart y) : ¬ x.Same y := by
  obtain ⟨n, h⟩ := h
  intro k
  obtain ⟨k₁,k₂⟩ := k n
  omega

theorem same_iff_not_apart {x y : RealName} : x.Same y ↔ ¬ x.Apart y := by
  constructor
  · intro h k
    exact apart_not_same k h
  · intro h n
    constructor
    · by_cases p : x.lo n ≤ y.lo n + 2
      · exact p
      · exact False.elim (h ⟨n, Or.inr (by omega)⟩)
    · by_cases p : y.lo n ≤ x.lo n + 2
      · exact p
      · exact False.elim (h ⟨n, Or.inl (by omega)⟩)

/-- A descending path of closed binary cells of width 2^(-d) yields a
    nested real name. Its interval at precision n includes the entire cell
    at depth 2*n. No binary expansion of an input real is needed. -/
def ofBinaryCells (k : Nat → Int)
    (h : ∀ d, 2 * k d ≤ k (d+1) ∧ k (d+1) ≤ 2 * k d + 1) : RealName where
  lo n := k (2*n)
  nestedL n := by
    have h₁ := (h (2*n)).1
    have h₂ := (h (2*n+1)).1
    rw [show 2 * (n+1) = (2*n+1)+1 by omega]
    omega
  nestedR n := by
    have h₁ := (h (2*n)).2
    have h₂ := (h (2*n+1)).2
    rw [show 2 * (n+1) = (2*n+1)+1 by omega]
    omega

end RealName

/-- q n / 4^n is a dyadic Cauchy approximation with successive differences
    bounded by 8 / 4^(n+1). Independent of interval nesting. -/
structure CauchyName where
  q : Nat → Int
  lower : ∀ n, 4 * q n - 8 ≤ q (n+1)
  upper : ∀ n, q (n+1) ≤ 4 * q n + 8

/-- A regular dyadic Cauchy sequence yields nested intervals by rounding its
    approximation from two levels ahead to the nearest coarse-grid point. -/
def CauchyName.toRealName (x : CauchyName) : RealName where
  lo n := (x.q (n+2) + 8) / 16 - 1
  nestedL n := by
    have h := x.lower (n+2)
    change 4 * ((x.q (n+2) + 8) / 16 - 1) ≤ (x.q ((n+2)+1) + 8) / 16 - 1
    omega
  nestedR n := by
    have h := x.upper (n+2)
    change (x.q ((n+2)+1) + 8) / 16 - 1 ≤ 4 * ((x.q (n+2) + 8) / 16 - 1) + 6
    omega

/-- The center of the interval at each level gives dyadic Cauchy data. -/
def RealName.toCauchyName (x : RealName) : CauchyName where
  q n := x.lo n + 1
  lower n := by have h := x.nestedL n; omega
  upper n := by have h := x.nestedR n; omega

theorem RealName.roundTrip (x : RealName) :
    x.Same x.toCauchyName.toRealName := by
  intro n
  change x.lo n ≤ (x.lo (n+2) + 1 + 8)/16 - 1 + 2 ∧
    (x.lo (n+2) + 1 + 8)/16 - 1 ≤ x.lo n + 2
  have h₁ := x.nestedL n
  have h₂ := x.nestedL (n+1)
  have h₃ := x.nestedR n
  have h₄ := x.nestedR (n+1)
  change 4 * x.lo (n+1) ≤ x.lo (n+2) at h₂
  change x.lo (n+2) ≤ 4 * x.lo (n+1) + 6 at h₄
  constructor <;> omega

/-- In units of 1/4^(n+2), the fine approximation is within half a coarse
    unit of the center of the normalized interval. -/
theorem CauchyName.rounding_error (x : CauchyName) (n : Nat) :
    let center := x.toRealName.lo n + 1
    16 * center - 8 ≤ x.q (n+2) ∧ x.q (n+2) ≤ 16 * center + 8 := by
  dsimp [CauchyName.toRealName]
  constructor <;> omega

/-- A fixed error bound at every precision expresses equality of Cauchy
    limits. The constant 8 allows all pairs of names with the same limit. -/
def CauchyName.Same (x y : CauchyName) : Prop :=
  ∀ n, x.q n ≤ y.q n + 8 ∧ y.q n ≤ x.q n + 8

theorem CauchyName.same_iff_normalize (x y : CauchyName) :
    x.Same y ↔ x.toRealName.Same y.toRealName := by
  constructor
  · intro h n
    obtain ⟨h₁,h₂⟩ := h (n+2)
    dsimp [CauchyName.toRealName]
    constructor <;> omega
  · intro h n
    obtain ⟨h₁,h₂⟩ := h n
    dsimp [CauchyName.toRealName] at h₁ h₂
    have xl := x.lower n
    have xu := x.upper n
    have yl := y.lower n
    have yu := y.upper n
    have xl' : 4*x.q (n+1)-8 ≤ x.q (n+2) := x.lower (n+1)
    have xu' : x.q (n+2) ≤ 4*x.q (n+1)+8 := x.upper (n+1)
    have yl' : 4*y.q (n+1)-8 ≤ y.q (n+2) := y.lower (n+1)
    have yu' : y.q (n+2) ≤ 4*y.q (n+1)+8 := y.upper (n+1)
    constructor <;> omega

theorem CauchyName.roundTrip (x : CauchyName) :
    x.Same x.toRealName.toCauchyName := by
  apply (CauchyName.same_iff_normalize _ _).2
  exact x.toRealName.roundTrip

/-! ## Finite interval lengths on a common integer grid -/

/-- Endpoints on one integer grid. The width of a reversed interval is zero. -/
structure Box where
  lo : Int
  hi : Int
  deriving Repr

namespace Box

def width (j : Box) : Int := max 0 (j.hi - j.lo)

/-- Length of the intersection, in units of the common grid. -/
def overlap (j i : Box) : Int :=
  max 0 (min j.hi i.hi - max j.lo i.lo)

def left (j : Box) (p : Int) : Box := ⟨j.lo, p⟩
def right (j : Box) (p : Int) : Box := ⟨p, j.hi⟩
def scale (j : Box) : Box := ⟨4*j.lo, 4*j.hi⟩

theorem width_nonneg (j : Box) : 0 ≤ j.width := by
  unfold width
  omega

theorem width_scale (j : Box) : j.scale.width = 4*j.width := by
  unfold width scale
  dsimp
  omega

theorem width_split (j : Box) (p : Int) (hl : j.lo ≤ p) (hr : p ≤ j.hi) :
    (j.left p).width + (j.right p).width = j.width := by
  dsimp [left, right, width]
  omega

theorem overlap_nonneg (j i : Box) : 0 ≤ j.overlap i := by
  unfold overlap
  omega

theorem overlap_le_width (j i : Box) : j.overlap i ≤ i.width := by
  unfold overlap width
  omega

theorem overlap_split (j i : Box) (p : Int) (hl : j.lo ≤ p) (hr : p ≤ j.hi) :
    (j.left p).overlap i + (j.right p).overlap i = j.overlap i := by
  dsimp [overlap, left, right]
  omega

theorem overlap_scale (j i : Box) :
    j.scale.overlap i.scale = 4 * j.overlap i := by
  dsimp [overlap, scale]
  omega

theorem overlap_of_covers (j i : Box) (hl : i.lo ≤ j.lo) (hr : j.hi ≤ i.hi) :
    j.overlap i = j.width := by
  unfold overlap width
  omega

/-- Sum of the intersections with j, counting multiplicity. -/
def load (j : Box) : List Box → Int
  | [] => 0
  | i :: xs => j.overlap i + j.load xs

/-- Sum of the widths, counting multiplicity. -/
def total : List Box → Int
  | [] => 0
  | i :: xs => i.width + total xs

theorem load_nonneg (j : Box) (xs : List Box) : 0 ≤ j.load xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons i xs ih =>
    exact Int.add_nonneg (overlap_nonneg j i) ih

theorem load_le_total (j : Box) (xs : List Box) : j.load xs ≤ total xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons i xs ih =>
    exact Int.add_le_add (overlap_le_width j i) ih

theorem load_append (j : Box) (xs ys : List Box) :
    j.load (xs ++ ys) = j.load xs + j.load ys := by
  induction xs with
  | nil => simp [load]
  | cons i xs ih => simp [load, ih, Int.add_assoc]

theorem load_split (j : Box) (xs : List Box) (p : Int)
    (hl : j.lo ≤ p) (hr : p ≤ j.hi) :
    (j.left p).load xs + (j.right p).load xs = j.load xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [load]
    have h := overlap_split j i p hl hr
    omega

theorem load_scale (j : Box) (xs : List Box) :
    j.scale.load (xs.map scale) = 4 * j.load xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, load, overlap_scale, ih]
    omega

theorem width_le_load_of_covers (j : Box) (xs : List Box) (i : Box)
    (hm : i ∈ xs) (hl : i.lo ≤ j.lo) (hr : j.hi ≤ i.hi) :
    j.width ≤ j.load xs := by
  induction xs with
  | nil => cases hm
  | cons b xs ih =>
    cases List.mem_cons.mp hm with
    | inl he =>
      subst b
      have ho := overlap_of_covers j i hl hr
      have hn := load_nonneg j xs
      simp only [load]
      omega
    | inr hm =>
      have ho := overlap_nonneg j b
      have hx := ih hm
      simp only [load]
      omega

end Box

/-! ## Countable families of dyadic intervals -/

abbrev Cover := Nat → List Box
abbrev totalWidth := Box.total

def Admissible (c : Cover) : Prop := ∀ b, totalWidth (c b) ≤ 32

def history (c : Cover) : Nat → List Box
  | 0 => []
  | n+1 => (history c n).map Box.scale ++ c n

def stepWidth : Nat → Int
  | 0 => 16
  | n+1 => 2 * stepWidth n

def cell (s : Nat) (k : Int) : Box := ⟨k * stepWidth s, (k+1) * stepWidth s⟩

theorem stepWidth_pos (s : Nat) : 0 < stepWidth s := by
  induction s with
  | zero => decide
  | succ n ih => rw [stepWidth]; omega

/-- A box from batch b persists on every subsequent common grid. -/
theorem history_scale_from (c : Cover) (b : Nat) (i : Box) (hi : i ∈ c b) (d : Nat) :
    ∃ j ∈ history c (b+1+d),
      j.lo = i.lo * 4^d ∧ j.hi = i.hi * 4^d := by
  induction d with
  | zero =>
    refine ⟨i, List.mem_append_right _ hi, ?_, ?_⟩ <;> simp
  | succ d ih =>
    obtain ⟨j,hj,hlo,hhi⟩ := ih
    refine ⟨j.scale, List.mem_append_left _ (List.mem_map_of_mem hj), ?_, ?_⟩
    · simp [Box.scale, hlo, Int.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · simp [Box.scale, hhi, Int.pow_succ, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem stepWidth_at_batch (b : Nat) : stepWidth (2*(b+3)) = 4^(b+5) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2*(b+1+3) = (2*(b+3)+1)+1 by omega]
    change 2 * (2 * stepWidth (2*(b+3))) = 4^(b+1+5)
    rw [ih, show b+1+5 = (b+5)+1 by omega]
    exact (show 2 * (2 * (4 : Int)^(b+5)) = (4 : Int)^(b+5) * 4 by omega).trans
      (Int.pow_succ 4 (b+5)).symm

/-- At depth 2*(b+3), a single cell is exactly one unit of the grid
    on which batch b was given. -/
theorem history_contains_cell (c : Cover) (b : Nat) (i : Box) (hi : i ∈ c b)
    (k : Int) (hl : i.lo ≤ k) (hr : k+1 ≤ i.hi) :
    ∃ j ∈ history c (2*(b+3)), j.lo ≤ (cell (2*(b+3)) k).lo ∧
      (cell (2*(b+3)) k).hi ≤ j.hi := by
  obtain ⟨j,hj,hlo,hhi⟩ := history_scale_from c b i hi (b+5)
  rw [show b+1+(b+5) = 2*(b+3) by omega] at hj
  refine ⟨j,hj,?_,?_⟩
  · dsimp [cell]
    rw [hlo, stepWidth_at_batch]
    exact Int.mul_le_mul_of_nonneg_right hl (Int.pow_nonneg (by decide))
  · dsimp [cell]
    rw [hhi, stepWidth_at_batch]
    exact Int.mul_le_mul_of_nonneg_right hr (Int.pow_nonneg (by decide))

/-! ## Length of a countable union and its upper bound -/

namespace FiniteUnion

/-- An integer cell contributes one exactly when some interval contains
    its interior. Choice of endpoint convention does not affect length. -/
def mark (xs : List Box) (p : Int) : Int :=
  if xs.any (fun i => decide (i.lo ≤ p ∧ p < i.hi)) then 1 else 0

/-- Occupied unit cells in the window [u,u+w], counted without multiplicity. -/
def units (u : Int) : Nat → List Box → Int
  | 0, _ => 0
  | w+1, xs => units u w xs + mark xs (u + (w : Int))

private theorem mark_le_load (xs : List Box) (p : Int) :
    mark xs p ≤ (Box.mk p (p+1)).load xs := by
  unfold mark
  split
  next h =>
    obtain ⟨i, hm, hb⟩ := List.any_eq_true.mp h
    obtain ⟨hl, hr⟩ := of_decide_eq_true hb
    have he := Box.width_le_load_of_covers ⟨p, p+1⟩ xs i hm hl (by dsimp; omega)
    dsimp [Box.width] at he
    omega
  next => exact Box.load_nonneg _ _

theorem units_le_load (u : Int) (w : Nat) (xs : List Box) :
    units u w xs ≤ (Box.mk u (u + (w : Int))).load xs := by
  induction w with
  | zero =>
    simpa [units] using Box.load_nonneg (Box.mk u u) xs
  | succ w ih =>
    let p := u + (w : Int)
    have hm := mark_le_load xs p
    have hs := Box.load_split (Box.mk u (p+1)) xs p (by dsimp [p]; omega) (by dsimp; omega)
    dsimp [Box.left, Box.right, p] at hs hm
    simp only [units, Int.natCast_succ, ← Int.add_assoc]
    omega

theorem units_le_total (u : Int) (w : Nat) (xs : List Box) :
    units u w xs ≤ Box.total xs :=
  Int.le_trans (units_le_load u w xs) (Box.load_le_total _ xs)

private theorem mark_append (xs ys : List Box) (p : Int) :
    mark xs p ≤ mark (xs ++ ys) p ∧
    mark (xs ++ ys) p ≤ mark xs p + mark ys p := by
  unfold mark
  rw [List.any_append]
  generalize xs.any (fun i => decide (i.lo ≤ p ∧ p < i.hi)) = a
  generalize ys.any (fun i => decide (i.lo ≤ p ∧ p < i.hi)) = b
  cases a <;> cases b <;> decide

theorem units_append (u : Int) (w : Nat) (xs ys : List Box) :
    units u w xs ≤ units u w (xs ++ ys) ∧
    units u w (xs ++ ys) ≤ units u w xs + units u w ys := by
  induction w with
  | zero => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ w ih =>
    have hm := mark_append xs ys (u + (w : Int))
    simp only [units]
    constructor <;> omega

private theorem mark_scale (xs : List Box) (p r : Int) (hl : 0 ≤ r) (hr : r < 4) :
    mark (xs.map Box.scale) (4*p+r) = mark xs p := by
  unfold mark
  suffices h : (xs.map Box.scale).any (fun i => decide (i.lo ≤ 4*p+r ∧ 4*p+r < i.hi))
      = xs.any (fun i => decide (i.lo ≤ p ∧ p < i.hi)) by rw [h]
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons, List.any_cons, ih, Box.scale]
    congr 1
    apply decide_eq_decide.mpr
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> omega

theorem units_scale (u : Int) (w : Nat) (xs : List Box) :
    units (4*u) (4*w) (xs.map Box.scale) = 4 * units u w xs := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [show 4*(w+1) = (((4*w+1)+1)+1)+1 by omega]
    simp only [units, ih]
    change 4 * units u w xs +
        mark (xs.map Box.scale) (4*u+((4*w : Nat) : Int)) +
        mark (xs.map Box.scale) (4*u+((4*w+1 : Nat) : Int)) +
        mark (xs.map Box.scale) (4*u+((4*w+2 : Nat) : Int)) +
        mark (xs.map Box.scale) (4*u+((4*w+3 : Nat) : Int)) =
        4 * (units u w xs + mark xs (u + (w : Int)))
    let p := u + (w : Int)
    rw [show 4*u+((4*w : Nat) : Int) = 4*p+0 by dsimp [p]; omega,
        show 4*u+((4*w+1 : Nat) : Int) = 4*p+1 by dsimp [p]; omega,
        show 4*u+((4*w+2 : Nat) : Int) = 4*p+2 by dsimp [p]; omega,
        show 4*u+((4*w+3 : Nat) : Int) = 4*p+3 by dsimp [p]; omega]
    rw [mark_scale xs p 0 (by decide) (by decide),
        mark_scale xs p 1 (by decide) (by decide),
        mark_scale xs p 2 (by decide) (by decide),
        mark_scale xs p 3 (by decide) (by decide)]
    dsimp [p]
    omega

end FiniteUnion

/-- Number of unit cells in [0,1] at cover stage s. -/
def gridSize : Nat → Nat
  | 0 => 16
  | s+1 => 4 * gridSize s

theorem gridSize_eq (s : Nat) : gridSize s = 16 * 4^s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [gridSize, ih, Nat.pow_succ]
    omega

/-- Exact length of the stage-s union inside [0,1], in stage-s grid units. -/
def unionUnits (c : Cover) (s : Nat) : Int :=
  FiniteUnion.units 0 (gridSize s) (history c s)

theorem unionUnits_zero (c : Cover) : unionUnits c 0 = 0 := by rfl

/-- Enlarging the finite prefix adds at most the total length of the new batch.
    The factor 4 converts the old cell count to the new grid. -/
theorem unionUnits_step (c : Cover) (s : Nat) :
    4*unionUnits c s ≤ unionUnits c (s+1) ∧
    unionUnits c (s+1) ≤ 4*unionUnits c s + Box.total (c s) := by
  have hs := FiniteUnion.units_scale 0 (gridSize s) (history c s)
  have ha := FiniteUnion.units_append 0 (4*gridSize s) ((history c s).map Box.scale) (c s)
  have hb := FiniteUnion.units_le_total 0 (4*gridSize s) (c s)
  simp only [Int.mul_zero] at hs
  simp only [unionUnits, gridSize, history]
  constructor <;> omega

/-- Integer form of the uniform tail bound. Dividing by the stage-(s+k)
    grid size, the error from the stage-s union is at most (2/3)*4^(-s). -/
theorem unionUnits_tail (c : Cover) (hc : Admissible c) (s k : Nat) :
    (4:Int)^k * unionUnits c s ≤ unionUnits c (s+k) ∧
    3 * unionUnits c (s+k) + 32 ≤ (4:Int)^k * (3 * unionUnits c s + 32) := by
  induction k with
  | zero =>
    rw [Int.pow_zero, Int.one_mul, Int.one_mul]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ k ih =>
    have he := unionUnits_step c (s+k)
    have hb := hc (s+k)
    change Box.total (c (s+k)) ≤ 32 at hb
    rw [show s+(k+1) = (s+k)+1 by omega]
    rw [Int.pow_succ, Int.mul_comm ((4:Int)^k) 4, Int.mul_assoc, Int.mul_assoc]
    constructor <;> omega

/-- The normalized finite-union length never exceeds 2/3. -/
theorem unionUnits_bound (c : Cover) (hc : Admissible c) (s : Nat) :
    3 * unionUnits c s + 32 ≤ 32 * (4:Int)^s := by
  have h := (unionUnits_tail c hc 0 s).2
  simpa [unionUnits_zero, Int.mul_comm] using h

/-- The actual length of the countable union restricted to [0,1].
    The s-th approximation is the exact finite-union length rounded down
    to a multiple of 4^(-s). -/
def unionLength (c : Cover) (hc : Admissible c) : CauchyName where
  q s := unionUnits c s / 16
  lower s := by
    have h := (unionUnits_step c s).1
    omega
  upper s := by
    have h := (unionUnits_step c s).2
    have hb : Box.total (c s) ≤ 32 := hc s
    omega

/-- Every approximation to the countable-union length lies below 2/3. -/
theorem unionLength_upper (c : Cover) (hc : Admissible c) (s : Nat) :
    3 * (unionLength c hc).q s ≤ 2 * (4:Int)^s := by
  have h := unionUnits_bound c hc s
  change 3 * (unionUnits c s / 16) ≤ 2 * 4^s
  omega

/-- Sum of all interval lengths in the prefix, expressed on the stage-s grid. -/
def spentUnits (c : Cover) : Nat → Int
  | 0 => 0
  | s+1 => 4 * spentUnits c s + Box.total (c s)

private theorem total_nonneg (xs : List Box) : 0 ≤ Box.total xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih => exact Int.add_nonneg (Box.width_nonneg i) ih

theorem unionUnits_le_spent (c : Cover) (s : Nat) : unionUnits c s ≤ spentUnits c s := by
  induction s with
  | zero => exact Int.le_refl 0
  | succ s ih =>
    have h := (unionUnits_step c s).2
    rw [spentUnits]
    omega

/-- The series of lengths of the original intervals, including any parts
    outside [0,1]. The bound on the batches furnishes a convergence rate. -/
def sumLength (c : Cover) (hc : Admissible c) : CauchyName where
  q s := spentUnits c s / 16
  lower s := by
    have h := total_nonneg (c s)
    rw [spentUnits]
    omega
  upper s := by
    have h : Box.total (c s) ≤ 32 := hc s
    rw [spentUnits]
    omega

/-- Countable subadditivity for this interval family: the monotone finite
    approximations to the two sides converge, and the inequality holds at
    every precision, even after rounding both sides to the dyadic grid. -/
theorem unionLength_le_sum (c : Cover) (hc : Admissible c) (s : Nat) :
    (unionLength c hc).q s ≤ (sumLength c hc).q s :=
  Int.ediv_le_ediv (by decide : (0:Int) < 16) (unionUnits_le_spent c s)

/-! ## Computing a positive-deficit path -/

/-- Follow the child with the larger estimate of uncovered length.
    The argument is an integer-valued function on binary cells. -/
def descending (mass : Nat → Int → Int) : Nat → Int
  | 0 => 0
  | s+1 =>
    let k := descending mass s
    if mass (s+1) (2*k) ≥ mass (s+1) (2*k+1) then 2*k else 2*k+1

theorem descending_zero (mass : Nat → Int → Int) : descending mass 0 = 0 := rfl

theorem descending_child (mass : Nat → Int → Int) (s : Nat) :
    2*descending mass s ≤ descending mass (s+1) ∧
    descending mass (s+1) ≤ 2*descending mass s+1 := by
  rw [descending]
  split <;> constructor <;> omega

/-- Losing at most 32 fine-grid units per refinement preserves a deficit
    of 16 grid units along an explicit path. This statement is independent
    of the interpretation of the estimates, and uses no choice principle. -/
theorem positive_path (mass : Nat → Int → Int)
    (hm : ∀ s k, 4*mass s k ≤ mass (s+1) (2*k) + mass (s+1) (2*k+1) + 32)
    (h0 : 16 ≤ mass 0 0) (s : Nat) : 16 ≤ mass s (descending mass s) := by
  induction s with
  | zero => exact h0
  | succ s ih =>
    have h := hm s (descending mass s)
    rw [descending]
    split <;> omega

/-! ## Binary cells at arbitrary starting precision -/

/-- Width of a depth-d binary cell in the stage-(p+d) integer grid. -/
def windowWidth (p d : Nat) : Nat := gridSize p * 2^d

def pathWindow (p d : Nat) (k : Int) : Box :=
  ⟨k*(windowWidth p d : Int), (k+1)*(windowWidth p d : Int)⟩

/-- For each binary path starting at [0,1], some finite prefix of the
    interval family contains a full cell on that path. -/
def CoversPaths (c : Cover) : Prop :=
  ∀ (p : Nat) (k : Nat → Int), k 0 = 0 →
    (∀ d, 2*k d ≤ k (d+1) ∧ k (d+1) ≤ 2*k d+1) →
    ∃ d i, i ∈ history c (p+d) ∧ i.lo ≤ (pathWindow p d (k d)).lo ∧
      (pathWindow p d (k d)).hi ≤ i.hi

/-! ## A full cover has full length -/

namespace FiniteUnion

theorem units_split (u : Int) (w v : Nat) (xs : List Box) :
    units u (w+v) xs = units u w xs + units (u+(w : Int)) v xs := by
  induction v with
  | zero => simp [units]
  | succ v ih =>
    change units u (w+v) xs + mark xs (u+((w+v : Nat) : Int)) =
      units u w xs + (units (u+(w:Int)) v xs + mark xs ((u+(w:Int)) + (v:Int)))
    rw [ih, Int.natCast_add]
    simp only [Int.add_assoc]

theorem units_le_size (u : Int) (w : Nat) (xs : List Box) :
    units u w xs ≤ (w : Int) := by
  induction w with
  | zero => exact Int.le_refl 0
  | succ w ih =>
    have h : mark xs (u+(w : Int)) ≤ 1 := by
      unfold mark
      split <;> decide
    simp only [units, Int.natCast_succ]
    omega

theorem units_of_covers (u : Int) (w : Nat) (xs : List Box) (i : Box)
    (hm : i ∈ xs) (hl : i.lo ≤ u) (hr : u+(w : Int) ≤ i.hi) :
    units u w xs = (w : Int) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h : xs.any (fun j => decide (j.lo ≤ u+(w : Int) ∧ u+(w : Int) < j.hi)) = true :=
      List.any_eq_true.mpr ⟨i, hm, decide_eq_true (by constructor <;> omega)⟩
    have hh := ih (by omega)
    simp only [units, hh, mark, h, if_true, Int.natCast_succ]

end FiniteUnion

/-- Remaining uncovered grid units in the depth-d cell. -/
private def deficit (c : Cover) (p d : Nat) (k : Int) : Int :=
  (windowWidth p d : Int) -
    FiniteUnion.units (k*(windowWidth p d : Int)) (windowWidth p d) (history c (p+d))

private theorem width_succ (p d : Nat) : windowWidth p (d+1) = 2 * windowWidth p d := by
  simp [windowWidth, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

private theorem deficit_step (c : Cover) (N : Nat) (hc : ∀ b, N ≤ b → Box.total (c b) ≤ 32)
    (p : Nat) (hp : N ≤ p) (d : Nat) (k : Int) :
    4 * deficit c p d k ≤ deficit c p (d+1) (2*k) + deficit c p (d+1) (2*k+1) + 32 := by
  let w := windowWidth p d
  let u := k*(w : Int)
  let xs := history c (p+d)
  let ys := c (p+d)
  let zs := xs.map Box.scale ++ ys
  have ha := (FiniteUnion.units_append (4*u) (4*w) (xs.map Box.scale) ys).2
  have hs := FiniteUnion.units_scale u w xs
  have hb := FiniteUnion.units_le_total (4*u) (4*w) ys
  have hcap : Box.total ys ≤ 32 := hc (p+d) (by omega)
  have hcut := FiniteUnion.units_split (4*u) (2*w) (2*w) zs
  rw [show 2*w+2*w = 4*w by omega] at hcut
  have hleft : (2*k)*(↑(2*w) : Int) = 4*u := by
    change (2*k)*(↑(2*w) : Int) = 4*(k*(w : Int))
    rw [Int.natCast_mul]
    change (2*k)*(2*(w:Int)) = (2*2)*(k*(w:Int))
    ac_rfl
  have hright : (2*k+1)*(↑(2*w) : Int) = 4*u+(↑(2*w) : Int) := by
    rw [Int.add_mul, Int.one_mul, hleft]
  simp only [deficit, width_succ, Nat.add_succ, history]
  change 4*((w:Int) - FiniteUnion.units u w xs) ≤
    ((↑(2*w):Int) - FiniteUnion.units ((2*k)*(↑(2*w):Int)) (2*w) zs) +
    ((↑(2*w):Int) - FiniteUnion.units ((2*k+1)*(↑(2*w):Int)) (2*w) zs) + 32
  rw [hleft, hright]
  change FiniteUnion.units (4*u) (4*w) zs ≤ _ at ha
  omega

/-- A pointwise cover with an effectively small tail has at most fifteen
    uncovered grid units in every sufficiently late finite approximation. -/
theorem full_cover_deficit (c : Cover) (N : Nat) (hc : ∀ b, N ≤ b → Box.total (c b) ≤ 32)
    (hcover : CoversPaths c) (p : Nat) (hp : N ≤ p) :
    (gridSize p : Int) - unionUnits c p < 16 := by
  by_cases h : (gridSize p : Int) - unionUnits c p < 16
  · exact h
  · have h0 : 16 ≤ deficit c p 0 0 := by
      have hx : 16 ≤ (gridSize p : Int) - unionUnits c p := by omega
      simpa [deficit, windowWidth, unionUnits] using hx
    let mass := deficit c p
    obtain ⟨d,i,him,hl,hr⟩ := hcover p (descending mass) (descending_zero mass) (descending_child mass)
    have hpos := positive_path mass (deficit_step c N hc p hp) h0 d
    let k := descending mass d
    let w := windowWidth p d
    have hhit := FiniteUnion.units_of_covers (k*(w:Int)) w (history c (p+d)) i him hl
      (by have hi : (k+1)*(w:Int) ≤ i.hi := hr; rw [Int.add_mul, Int.one_mul] at hi; exact hi)
    change 16 ≤ (w:Int) - FiniteUnion.units (k*(w:Int)) w (history c (p+d)) at hpos
    omega

private theorem gridSize_min (N : Nat) : 16 ≤ (gridSize N : Int) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [gridSize, Int.natCast_mul]
    omega

private theorem round_step (a b g : Int) (hg : 16 ≤ g) (hl : 4*a ≤ b)
    (hr : b ≤ 4*a+32) :
    4*(a/g)-8 ≤ b/g ∧ b/g ≤ 4*(a/g)+8 := by
  have hp : 0 < g := by omega
  have h₁ := Int.ediv_mul_le a (Int.ne_of_gt hp)
  have h₂ := Int.lt_ediv_add_one_mul_self a hp
  rw [Int.add_mul, Int.one_mul] at h₂
  constructor
  · apply Int.le_ediv_of_mul_le hp
    rw [Int.sub_mul, Int.mul_assoc]
    omega
  · apply Int.ediv_le_of_le_mul hp
    rw [Int.add_mul, Int.mul_assoc]
    omega

/-- Length of a union with unrestricted initial batches and a geometrically
    bounded tail. At precision n its finite approximation uses stage N+n. -/
def unionLengthFrom (c : Cover) (N : Nat) (hc : ∀ b, N ≤ b → Box.total (c b) ≤ 32) :
    CauchyName where
  q n := unionUnits c (N+n) / (gridSize N : Int)
  lower n := by
    have h := unionUnits_step c (N+n)
    have hcap := hc (N+n) (by omega)
    exact (round_step _ _ _ (gridSize_min N) h.1 (by omega)).1
  upper n := by
    have h := unionUnits_step c (N+n)
    have hcap := hc (N+n) (by omega)
    exact (round_step _ _ _ (gridSize_min N) h.1 (by omega)).2

/-- The constant real one, in regular dyadic Cauchy form. -/
def cauchyOne : CauchyName where
  q n := (4:Int)^n
  lower n := by rw [Int.pow_succ]; omega
  upper n := by rw [Int.pow_succ]; omega

private theorem gridSize_shift (p n : Nat) :
    (gridSize (p+n) : Int) = (4:Int)^n * (gridSize p : Int) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show p+(n+1) = (p+n)+1 by omega, gridSize, Int.natCast_mul, ih, Int.pow_succ]
    change 4*(4^n*(gridSize p:Int)) = (4^n*4)*(gridSize p:Int)
    ac_rfl

/-- A path-covering union with an effectively bounded tail has length one. -/
theorem length_of_full_cover (c : Cover) (N : Nat) (hc : ∀ b, N ≤ b → Box.total (c b) ≤ 32)
    (hcover : CoversPaths c) : (unionLengthFrom c N hc).Same cauchyOne := by
  intro n
  let g := (gridSize N : Int)
  have hg : 16 ≤ g := gridSize_min N
  have hp : 0 < g := by omega
  have hu := FiniteUnion.units_le_size 0 (gridSize (N+n)) (history c (N+n))
  change unionUnits c (N+n) ≤ (gridSize (N+n) : Int) at hu
  have hd := full_cover_deficit c N hc hcover (N+n) (by omega)
  rw [gridSize_shift] at hu hd
  let q := (4:Int)^n
  have h₁ : unionUnits c (N+n)/g ≤ q := Int.ediv_le_of_le_mul hp hu
  have h₂ : q-1 ≤ unionUnits c (N+n)/g := by
    apply Int.le_ediv_of_mul_le hp
    rw [Int.sub_mul, Int.one_mul]
    change q*g - unionUnits c (N+n) < 16 at hd
    omega
  change unionUnits c (N+n)/g ≤ q+8 ∧ q ≤ unionUnits c (N+n)/g+8
  constructor <;> omega

/-! ## A quantitative witness for small covers -/

/- At stage s the common grid has denominator 16 * 4^s. Cell (s,k)
   is [k/2^s,(k+1)/2^s]. The next stage quarters the grid spacing,
   inserts one finite block, and retains one half of the current cell. -/

private theorem cell_width (s : Nat) (k : Int) :
    (cell s k).width = stepWidth s := by
  have h := stepWidth_pos s
  dsimp [Box.width, cell]
  rw [Int.add_mul, Int.one_mul]
  omega

private def midpoint (s : Nat) (k : Int) : Int := (2*k+1)*(2*stepWidth s)

private theorem halves (s : Nat) (k : Int) :
    ((cell s k).scale.left (midpoint s k)) = cell (s+1) (2*k) ∧
    ((cell s k).scale.right (midpoint s k)) = cell (s+1) (2*k+1) := by
  constructor <;> congr 1 <;>
    simp [cell, stepWidth, Box.scale, Box.left, Box.right, midpoint,
      Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] <;> omega

private theorem midpoint_inside (s : Nat) (k : Int) :
    (cell s k).scale.lo ≤ midpoint s k ∧ midpoint s k ≤ (cell s k).scale.hi := by
  have h := stepWidth_pos s
  dsimp [cell, Box.scale, midpoint]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul]
  rw [show (2*k)*(2*stepWidth s) = 4*(k*stepWidth s) by
    change (2*k)*(2*stepWidth s) = (2*2)*(k*stepWidth s)
    ac_rfl]
  constructor <;> omega

/-- The child with the smaller sum of intersection lengths. Ties go left. -/
def nextIndex (s : Nat) (k : Int) (xs : List Box) : Int :=
  if (cell (s+1) (2*k)).load xs ≤ (cell (s+1) (2*k+1)).load xs then 2*k else 2*k+1

def escapingIndex (c : Cover) : Nat → Int
  | 0 => 0
  | s+1 => nextIndex s (escapingIndex c s) (history c (s+1))

theorem escaping_root (c : Cover) : escapingIndex c 0 = 0 := rfl

theorem escaping_child (c : Cover) (s : Nat) :
    2 * escapingIndex c s ≤ escapingIndex c (s+1) ∧
    escapingIndex c (s+1) ≤ 2 * escapingIndex c s + 1 := by
  change _ ≤ nextIndex _ _ _ ∧ nextIndex _ _ _ ≤ _
  unfold nextIndex
  split <;> constructor <;> omega

/-- The selected half gets at most half of the new parent load. -/
private theorem next_load (s : Nat) (k : Int) (xs : List Box) :
    2 * (cell (s+1) (nextIndex s k xs)).load xs ≤ (cell s k).scale.load xs := by
  obtain ⟨hl, hr⟩ := midpoint_inside s k
  have h := Box.load_split (cell s k).scale xs (midpoint s k) hl hr
  rw [(halves s k).1, (halves s k).2] at h
  unfold nextIndex
  split <;> omega

/-- The invariant is a positive lower bound on width minus load. The bound
    is 16 in the current grid's units. Loads count overlapping intervals
    separately, so this also certifies at least as much uncovered length. -/
theorem slack (c : Cover) (hc : Admissible c) (s : Nat) :
    (cell s (escapingIndex c s)).load (history c s) + 16 ≤ stepWidth s := by
  induction s with
  | zero => exact Int.le_refl 16
  | succ s ih =>
    let j := cell s (escapingIndex c s)
    have budget := hc s
    have fresh := Box.load_le_total j.scale (c s)
    have parent : j.scale.load (history c (s+1)) =
        4 * j.load (history c s) + j.scale.load (c s) := by
      rw [history, Box.load_append, Box.load_scale]
    have half := next_load s (escapingIndex c s) (history c (s+1))
    change 2 * (cell (s+1) (escapingIndex c (s+1))).load (history c (s+1)) ≤
      j.scale.load (history c (s+1)) at half
    change j.load (history c s) + 16 ≤ stepWidth s at ih
    change Box.total (c s) ≤ 32 at budget
    change _ ≤ 2 * stepWidth s
    omega

/-- No interval already seen can contain the selected cell, at any stage. -/
theorem escaping_history (c : Cover) (hc : Admissible c) (s : Nat)
    (i : Box) (hi : i ∈ history c s) :
    ¬ (i.lo ≤ (cell s (escapingIndex c s)).lo ∧ (cell s (escapingIndex c s)).hi ≤ i.hi) := by
  intro ⟨hl,hr⟩
  have h := Box.width_le_load_of_covers _ _ i hi hl hr
  rw [cell_width] at h
  have h' := slack c hc s
  omega

/-- At the depth matching a block's own grid, even a *single grid cell*
    on the selected path cannot be contained in an interval of that block. -/
theorem escaping_box (c : Cover) (hc : Admissible c) (b : Nat)
    (i : Box) (hi : i ∈ c b) :
    ¬ (i.lo ≤ escapingIndex c (2*(b+3)) ∧ escapingIndex c (2*(b+3)) + 1 ≤ i.hi) := by
  intro ⟨hl,hr⟩
  obtain ⟨j,hj,hlo,hhi⟩ := history_contains_cell c b i hi _ hl hr
  exact escaping_history c hc _ j hj ⟨hlo,hhi⟩

/-! ## Points of the unit interval -/

/-- Each enclosing interval meets [0,1]. This says 0 ≤ x ≤ 1 for its limit. -/
def RealName.InUnit (x : RealName) : Prop :=
  ∀ n, 0 ≤ x.lo n + 2 ∧ x.lo n ≤ (4 : Int)^n

private theorem inUnit_transfer {x y : RealName} (same : x.Same y) (h : x.InUnit) :
    y.InUnit := by
  intro n
  have h₁ := h (n+1)
  rw [Int.pow_succ] at h₁
  have h₂ := same (n+1)
  have h₃ := y.nestedL n
  have h₄ := y.nestedR n
  constructor <;> omega

theorem RealName.inUnit_congr {x y : RealName} (h : x.Same y) : x.InUnit ↔ y.InUnit :=
  ⟨inUnit_transfer h, inUnit_transfer (same_symm h)⟩

/-- The real selected by the interval-cover theorem. -/
def escapedReal (c : Cover) : RealName :=
  RealName.ofBinaryCells (escapingIndex c) (escaping_child c)

theorem binaryPath_inUnit (k : Nat → Int) (h₀ : k 0 = 0)
    (hk : ∀ d, 2*k d ≤ k (d+1) ∧ k (d+1) ≤ 2*k d+1) :
    (RealName.ofBinaryCells k hk).InUnit := by
  have bounds (n : Nat) : 0 ≤ k (2*n) ∧ k (2*n)+1 ≤ (4 : Int)^n := by
    induction n with
    | zero =>
      show 0 ≤ k 0 ∧ k 0 + 1 ≤ (4:Int)^0
      rw [h₀]
      constructor <;> decide
    | succ n ih =>
      have h₁ := hk (2*n)
      have h₂ := hk (2*n+1)
      rw [show 2*(n+1) = (2*n+1)+1 by omega, Int.pow_succ]
      constructor <;> omega
  intro n
  change 0 ≤ k (2*n)+2 ∧ k (2*n) ≤ _
  have h := bounds n
  constructor <;> omega

theorem escapedReal_inUnit (c : Cover) : (escapedReal c).InUnit :=
  binaryPath_inUnit (escapingIndex c) (escaping_root c) (escaping_child c)

/-! ## Pointwise membership in an open union -/

/-- An enclosure for x is strictly inside the open interval with endpoints
    i.lo / 4^(b+3) and i.hi / 4^(b+3), at some finite refinement d. -/
def InOpenBox (x : RealName) (b : Nat) (i : Box) : Prop :=
  ∃ d : Nat, i.lo * 4^d < x.lo (b+3+d) ∧ x.lo (b+3+d) + 2 < i.hi * 4^d

private theorem inOpenBox_transfer {x y : RealName} {b : Nat} {i : Box}
    (hs : x.Same y) (hm : InOpenBox x b i) : InOpenBox y b i := by
  obtain ⟨d,hl,hr⟩ := hm
  have h₁ := x.nestedL (b+3+d)
  have h₂ := x.nestedR (b+3+d)
  obtain ⟨h₃,h₄⟩ := hs ((b+3+d)+1)
  refine ⟨d+1, ?_⟩
  rw [show b+3+(d+1) = (b+3+d)+1 by omega, Int.pow_succ]
  simp only [← Int.mul_assoc]
  constructor <;> omega

theorem inOpenBox_congr {x y : RealName} (h : x.Same y) (b : Nat) (i : Box) :
    InOpenBox x b i ↔ InOpenBox y b i :=
  ⟨inOpenBox_transfer h, inOpenBox_transfer (RealName.same_symm h)⟩

/-- All finer unit cells of the binary path are included in the original
    cell after transport to the finer integer grid. -/
private theorem path_refines (c : Cover) (m d : Nat) :
    escapingIndex c (2*m) * 4^d ≤ escapingIndex c (2*(m+d)) ∧
    escapingIndex c (2*(m+d)) + 1 ≤ (escapingIndex c (2*m)+1) * 4^d := by
  induction d with
  | zero =>
    rw [Int.pow_zero, Int.mul_one, Int.mul_one]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ d ih =>
    have h₁ := escaping_child c (2*(m+d))
    have h₂ := escaping_child c (2*(m+d)+1)
    rw [show 2*(m+(d+1)) = (2*(m+d)+1)+1 by omega, Int.pow_succ]
    simp only [← Int.mul_assoc]
    constructor <;> omega

theorem escapedReal_outside (c : Cover) (hc : Admissible c) (b : Nat)
    (i : Box) (hi : i ∈ c b) : ¬ InOpenBox (escapedReal c) b i := by
  obtain hf := escaping_box c hc b i hi
  rintro ⟨d, hl, hr⟩
  change i.lo * 4^d < escapingIndex c (2*(b+3+d)) at hl
  change escapingIndex c (2*(b+3+d)) + 2 < i.hi * 4^d at hr
  have hpath := path_refines c (b+3) d
  have hn : 0 ≤ (4:Int)^d := Int.pow_nonneg (by decide)
  by_cases h : i.lo ≤ escapingIndex c (2*(b+3))
  · have h' : i.hi ≤ escapingIndex c (2*(b+3)) := by
      apply Int.le_of_not_gt
      intro hint
      exact hf ⟨h, Int.add_one_le_iff.mpr hint⟩
    clear hf
    have h'' := Int.mul_le_mul_of_nonneg_right h' hn
    omega
  · clear hf
    have h' : escapingIndex c (2*(b+3)) + 1 ≤ i.lo := by omega
    have h'' := Int.mul_le_mul_of_nonneg_right h' hn
    omega

/-- The point-set union of all these countably many open intervals. -/
def InUnion (x : RealName) (c : Cover) : Prop :=
  ∃ b i, i ∈ c b ∧ InOpenBox x b i

theorem small_open_union_omits_point (c : Cover) (hc : Admissible c) :
    ∃ x : RealName, x.InUnit ∧ ¬ InUnion x c := by
  refine ⟨escapedReal c, escapedReal_inUnit c, ?_⟩
  rintro ⟨b,i,hi,hm⟩
  exact escapedReal_outside c hc b i hi hm

theorem inUnion_congr {x y : RealName} (h : x.Same y) (c : Cover) :
    InUnion x c ↔ InUnion y c := by
  constructor
  · rintro ⟨b,i,hi,hx⟩
    exact ⟨b,i,hi,(inOpenBox_congr h b i).mp hx⟩
  · rintro ⟨b,i,hi,hy⟩
    exact ⟨b,i,hi,(inOpenBox_congr h b i).mpr hy⟩

/-! ## From pointwise coverage to full length -/

private theorem four_pow_add (a b : Nat) : (4:Int)^(a+b) = 4^a * 4^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ, Int.pow_succ, ih, Int.pow_succ 4 b, Int.mul_assoc]

/-- Change units from the binary cell at depth 2*n to the common grid at
    stage p+2*n, whose denominator is 16 * 4^(p+2*n). -/
private theorem even_windowWidth (p n : Nat) :
    (windowWidth p (2*n) : Int) = 4^(p+2+n) := by
  simp only [windowWidth, gridSize_eq, Nat.pow_mul, Int.natCast_mul, Int.natCast_pow]
  rw [four_pow_add, four_pow_add p 2]
  have sixteen : (4:Int)^2 = 16 := by decide
  rw [sixteen]
  change 16 * (4:Int)^p * 4^n = 4^p * 16 * 4^n
  rw [Int.mul_comm 16]

/-- A pointwise open cover covers some whole binary cell along every path,
    on any starting grid. The extra refinement comes directly from openness. -/
theorem coversPaths_of_cover (c : Cover)
    (h : ∀ x : RealName, x.InUnit → InUnion x c) : CoversPaths c := by
  intro p k h₀ hk
  let x := RealName.ofBinaryCells k hk
  obtain ⟨b,i,hm,d,hl,hr⟩ := h x (binaryPath_inUnit k h₀ hk)
  let n := b+3+d
  change i.lo * 4^d < k (2*n) at hl
  change k (2*n)+2 < i.hi * 4^d at hr
  let e := p+2+n
  obtain ⟨j,hj,hjl,hjr⟩ := history_scale_from c b i hm (d+e)
  have move : b+1+(d+e) = p+2*n := by dsimp [e,n]; omega
  rw [move] at hj
  refine ⟨2*n, j, hj, ?_, ?_⟩
  · change j.lo ≤ k (2*n) * (windowWidth p (2*n):Int)
    rw [hjl, even_windowWidth, four_pow_add d e, ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.pow_nonneg (by decide))
  · change (k (2*n)+1) * (windowWidth p (2*n):Int) ≤ j.hi
    rw [hjr, even_windowWidth, four_pow_add d e, ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.pow_nonneg (by decide))

/-- Pointwise covering of the unit interval forces its full length. The
    finite initial portion of the family is completely unrestricted. -/
theorem pointwise_cover_length_one (c : Cover) (N : Nat)
    (htail : ∀ b, N ≤ b → Box.total (c b) ≤ 32)
    (covers : ∀ x : RealName, x.InUnit → InUnion x c) :
    (unionLengthFrom c N htail).Same cauchyOne :=
  length_of_full_cover c N htail (coversPaths_of_cover c covers)

/-- The upper and lower length inequalities contradict one another for a
    small family. At precision 3 the unit is 64, the upper bound is 42,
    and equality of Cauchy names allows at most 8 units of error. -/
theorem no_small_full_cover_by_length (c : Cover) (hc : Admissible c) :
    ¬ (∀ x : RealName, x.InUnit → InUnion x c) := by
  intro covers
  have same := pointwise_cover_length_one c 0 (fun b _ => hc b) covers
  have lower := (same 3).2
  have upper := unionLength_upper c hc 3
  change 64 ≤ unionUnits c 3 / 16 + 8 at lower
  change 3 * (unionUnits c 3 / 16) ≤ 2 * 64 at upper
  omega

/-! ## Application to Burns's open intervals -/

/-- A dyadic rational enlargement of the interval naming x at level n.
    Its represented endpoints are the integers in this box divided by 4^n. -/
def paddedBox (x : RealName) (n : Nat) (padding : Int) : Box :=
  ⟨x.lo n - padding, x.lo n + 2 + padding⟩

/-- In block b, the two centers have original Burns radii 4 and 2 units
    on the grid 4^(b+3), for ε=1/4 and first index i=1. -/
def burnsCover (f : Nat → RealName) : Cover := fun b =>
  [paddedBox (f (2*b)) (b+3) 8, paddedBox (f (2*b+1)) (b+3) 6]

theorem burnsCover_admissible (f : Nat → RealName) : Admissible (burnsCover f) := by
  intro b
  dsimp [burnsCover, totalWidth, Box.total, Box.width, paddedBox]
  omega

/-- A gap larger than r grid units separates the entire two enclosures.
    The actual distance is therefore greater than r / 4^n. -/
def gapAt (x y : RealName) (n : Nat) (r : Int) : Prop :=
  x.lo n + 2 + r < y.lo n ∨ y.lo n + 2 + r < x.lo n

private theorem gap_of_paddedBox (c : Cover) (hc : Admissible c)
    (b : Nat) (x : RealName) (p : Int) (hm : paddedBox x (b+3) p ∈ c b) :
    gapAt (escapedReal c) x (b+3) (p-2) := by
  have h := escaping_box c hc b (paddedBox x (b+3) p) hm
  dsimp [paddedBox] at h
  dsimp [gapAt, escapedReal, RealName.ofBinaryCells]
  by_cases h₁ : x.lo (b+3) - p ≤ escapingIndex c (2*(b+3))
  · have h₂ : ¬ (escapingIndex c (2*(b+3)) + 1 ≤ x.lo (b+3)+2+p) :=
      fun hr => h ⟨h₁, hr⟩
    right
    omega
  · left
    omega

/-- At the known precision b+3, the constructed real misses both original
    open intervals of block b, with room to spare around their boundaries. -/
theorem burns_fixed_gaps (f : Nat → RealName) (b : Nat) :
    gapAt (escapedReal (burnsCover f)) (f (2*b)) (b+3) 6 ∧
    gapAt (escapedReal (burnsCover f)) (f (2*b+1)) (b+3) 4 := by
  constructor
  · exact gap_of_paddedBox (burnsCover f) (burnsCover_admissible f) b
      (f (2*b)) 8 (by simp [burnsCover])
  · exact gap_of_paddedBox (burnsCover f) (burnsCover_admissible f) b
      (f (2*b+1)) 6 (by simp [burnsCover])

/-- Refining the grid multiplies this integer radius by four at each step. -/
private def refineRadius (r : Int) : Nat → Int
  | 0 => r
  | d+1 => 4 * refineRadius r d

/-- An open ball of radius r / 4^n. The strict inequalities certify that
    every pair of points in the two finer enclosures is closer than this. -/
def inOpenBallAt (x y : RealName) (n : Nat) (r : Int) : Prop :=
  ∃ d, x.lo (n+d) + 2 < y.lo (n+d) + refineRadius r d ∧
    y.lo (n+d) + 2 < x.lo (n+d) + refineRadius r d

/-- Express the ball test in ordinary powers on a common rational grid. -/
theorem inOpenBallAt_witness {x y : RealName} {n : Nat} {r : Int}
    (h : inOpenBallAt x y n r) :
    ∃ d : Nat, x.lo (n+d)+2 < y.lo (n+d)+r*4^d ∧
      y.lo (n+d)+2 < x.lo (n+d)+r*4^d := by
  have units (d : Nat) : refineRadius r d = r*4^d := by
    induction d with
    | zero => simp [refineRadius]
    | succ d ih => rw [refineRadius, ih, Int.pow_succ]; ac_rfl
  obtain ⟨d, h₁, h₂⟩ := h
  exact ⟨d, (units d) ▸ h₁, (units d) ▸ h₂⟩

private theorem two_level_bounds (x : RealName) (k : Nat) :
    16*x.lo k ≤ x.lo (k+2) ∧ x.lo (k+2)+2 ≤ 16*(x.lo k+2) := by
  have l := x.nestedL k
  have h := x.nestedR k
  have ll : 4*x.lo (k+1) ≤ x.lo (k+2) := x.nestedL (k+1)
  have hh : x.lo (k+2) ≤ 4*x.lo (k+1)+6 := x.nestedR (k+1)
  constructor <;> omega

private theorem inOpenBallAt_transfer {x x' y y' : RealName}
    (hx : x.Same x') (hy : y.Same y') (n : Nat) (r : Int) :
    inOpenBallAt x y n r → inOpenBallAt x' y' n r := by
  rintro ⟨d, u, v⟩
  have h₁ := two_level_bounds x (n+d)
  have h₂ := two_level_bounds y (n+d)
  have h₃ := hx ((n+d)+2)
  have h₄ := hy ((n+d)+2)
  refine ⟨d+2, ?_⟩
  change x'.lo ((n+d)+2) + 2 < y'.lo ((n+d)+2) + 4*(4*refineRadius r d) ∧
    y'.lo ((n+d)+2) + 2 < x'.lo ((n+d)+2) + 4*(4*refineRadius r d)
  constructor <;> omega

theorem inOpenBallAt_congr {x x' y y' : RealName}
    (hx : x.Same x') (hy : y.Same y') (n : Nat) (r : Int) :
    inOpenBallAt x y n r ↔ inOpenBallAt x' y' n r :=
  ⟨inOpenBallAt_transfer hx hy n r,
   inOpenBallAt_transfer (RealName.same_symm hx) (RealName.same_symm hy) n r⟩

private theorem gapAt_refine (x y : RealName) (n : Nat) (r : Int) (g : gapAt x y n r)
    (d : Nat) : gapAt x y (n+d) (refineRadius r d) := by
  induction d with
  | zero => exact g
  | succ d ih =>
    have xl := x.nestedL (n+d)
    have xr := x.nestedR (n+d)
    have yl := y.nestedL (n+d)
    have yr := y.nestedR (n+d)
    change gapAt x y ((n+d)+1) (4*refineRadius r d)
    unfold gapAt at ih ⊢
    omega

private theorem gapAt_outside {x y : RealName} {n : Nat} {r : Int}
    (g : gapAt x y n r) : ¬ inOpenBallAt x y n r := by
  rintro ⟨d, p, q⟩
  have h := gapAt_refine x y n r g d
  unfold gapAt at h
  omega

/-- The radius in units of the block's grid. In real units, this is
    2^(-(i+4)), half the length (1/4) / 2^(i+1) for the i-th entry. -/
def burnsRadius (i : Nat) : Int := if i % 2 = 0 then 4 else 2

private theorem burnsRadius_lower (i : Nat) : 2 ≤ burnsRadius i := by
  unfold burnsRadius
  split <;> decide

def burnsInterval (f : Nat → RealName) (i : Nat) (x : RealName) : Prop :=
  inOpenBallAt x (f i) (i/2+3) (burnsRadius i)

theorem burns_center_mem (f : Nat → RealName) (i : Nat) : burnsInterval f i (f i) := by
  have h := burnsRadius_lower i
  refine ⟨1, ?_⟩
  simp only [refineRadius]
  constructor <;> omega

private theorem burns_gap (f : Nat → RealName) (i : Nat) :
    gapAt (escapedReal (burnsCover f)) (f i) (i/2+3) (burnsRadius i) := by
  let b := i/2
  have hg := burns_fixed_gaps f b
  change gapAt _ (f i) (b+3) _
  unfold burnsRadius
  split
  · rename_i he
    have hi : 2*b = i := by dsimp [b]; omega
    have h := hg.1
    rw [hi] at h
    unfold gapAt at h ⊢
    omega
  · rename_i ho
    have hi : 2*b+1 = i := by dsimp [b]; omega
    have h := hg.2
    rw [hi] at h
    unfold gapAt at h ⊢
    omega

/-- Logical membership in the countable union is an existential over indices. -/
theorem burns_misses_union (f : Nat → RealName) :
    ¬ ∃ i, burnsInterval f i (escapedReal (burnsCover f)) := by
  rintro ⟨i, hi⟩
  exact gapAt_outside (burns_gap f i) hi

theorem burns_apart (f : Nat → RealName) (n : Nat) :
    (escapedReal (burnsCover f)).Apart (f n) := by
  have g := burns_gap f n
  have h := burnsRadius_lower n
  refine ⟨n/2+3, ?_⟩
  unfold gapAt at g
  omega

/-- The computed witness escapes even a sequence ranging over the whole line. -/
theorem uncountable_unit_interval (f : Nat → RealName) :
    ∃ x : RealName, x.InUnit ∧ ∀ n, x.Apart (f n) :=
  ⟨escapedReal (burnsCover f), escapedReal_inUnit _, burns_apart f⟩

/-- For zero-based entry i the open radius in physical units is 2^(-(i+4)).
    Equivalently, its diameter is (1/4) / 2^(i+1), as in Burns's proof. -/
theorem burns_radius_units (i : Nat) :
    burnsRadius i * (2:Int)^(i+4) = (4:Int)^(i/2+3) := by
  let b := i/2
  have evenPow (s : Nat) : (2:Int)^(2*s) = (4:Int)^s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [show 2*(s+1) = (2*s+1)+1 by omega, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ]
      omega
  have twoPow : (2:Int)^(2*(b+3)) = 4^(b+3) := evenPow _
  change _ = (4:Int)^(b+3)
  rw [← twoPow]
  unfold burnsRadius
  split
  · rename_i he
    have hi : 2*(b+3) = (i+4+1)+1 := by dsimp [b]; omega
    rw [hi, Int.pow_succ 2 (i+4+1), Int.pow_succ 2 (i+4)]
    omega
  · rename_i ho
    have hi : 2*(b+3) = (i+4)+1 := by dsimp [b]; omega
    rw [hi, Int.pow_succ 2 (i+4)]
    omega

/-! ## Rational upper covers approaching the original length budget -/

private theorem enclosure_refines (x : RealName) (n d : Nat) :
    x.lo n * 4^d ≤ x.lo (n+d) ∧ x.lo (n+d)+2 ≤ (x.lo n+2)*4^d := by
  induction d with
  | zero =>
    rw [Int.pow_zero, Int.mul_one, Int.mul_one]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ d ih =>
    have hl := x.nestedL (n+d)
    have hr := x.nestedR (n+d)
    change x.lo n * 4^(d+1) ≤ x.lo ((n+d)+1) ∧
      x.lo ((n+d)+1)+2 ≤ (x.lo n+2)*4^(d+1)
    rw [Int.pow_succ]
    simp only [← Int.mul_assoc]
    constructor <;> omega

/-- Use t extra base-four digits when enclosing the real centers. -/
private def sharpBatch (f : Nat → RealName) (t b : Nat) : List Box :=
  [paddedBox (f (2*b)) (t+b+3) (4*4^t), paddedBox (f (2*b+1)) (t+b+3) (2*4^t)]

def sharpCover (f : Nat → RealName) (t : Nat) : Cover := fun j =>
  if j < t then [] else sharpBatch f t (j-t)

private theorem sharp_active (f : Nat → RealName) (t b : Nat) :
    sharpCover f t (t+b) = sharpBatch f t b := by
  simp [sharpCover, Nat.not_lt_of_ge (Nat.le_add_right t b), show t+b-t = b by omega]

private theorem finer_ball_box (x y : RealName) (t b : Nat) (r : Int)
    (h : inOpenBallAt x y (b+3) r) :
    InOpenBox x (t+b) (paddedBox y (t+b+3) (r*4^t)) := by
  obtain ⟨d, h₁, h₂⟩ := inOpenBallAt_witness h
  have pos : 0 < (4:Int)^t := Int.pow_pos (by decide)
  have x₁ := enclosure_refines x (b+3+d) t
  have y₁ := enclosure_refines y (b+3+d) t
  have y₂ := enclosure_refines y (t+b+3) d
  have stage : b+3+d+t = t+b+3+d := by omega
  rw [stage] at x₁ y₁
  have left := Int.mul_lt_mul_of_pos_right h₂ pos
  have right := Int.mul_lt_mul_of_pos_right h₁ pos
  rw [Int.add_mul (x.lo _) (r*4^d)] at left
  rw [Int.add_mul (y.lo _) (r*4^d)] at right
  have rot : (r*(4:Int)^d)*4^t = (r*4^t)*4^d := by ac_rfl
  rw [rot] at left right
  refine ⟨d, ?_⟩
  dsimp [paddedBox]
  rw [Int.sub_mul, Int.add_mul]
  constructor <;> omega

/-- Every member of each original ball belongs to every padded cover. -/
theorem sharpCover_contains (f : Nat → RealName) (t i : Nat) (x : RealName)
    (h : burnsInterval f i x) : InUnion x (sharpCover f t) := by
  let b := i/2
  refine ⟨t+b, paddedBox (f i) (t+b+3) (burnsRadius i*4^t), ?_, finer_ball_box x (f i) t b _ h⟩
  rw [sharp_active]
  by_cases he : i%2 = 0
  · have hn : 2*b = i := by dsimp [b]; omega
    simp [sharpBatch, burnsRadius, he, hn]
  · have hn : 2*b+1 = i := by dsimp [b]; omega
    simp [sharpBatch, burnsRadius, he, hn]

/-- The two enclosures cost 4 units of their fine grid beyond the exact
    combined lengths 12*4^t of the two original balls. -/
theorem sharp_batch_width (f : Nat → RealName) (t b : Nat) :
    Box.total (sharpCover f t (t+b)) = 12*(4:Int)^t+4 := by
  rw [sharp_active]
  have p : 0 ≤ (4:Int)^t := Int.pow_nonneg (by decide)
  dsimp [sharpBatch, paddedBox, Box.total, Box.width]
  omega

private theorem spent_before (f : Nat → RealName) (t j : Nat) (hj : j ≤ t) :
    spentUnits (sharpCover f t) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h₁ : j < t := by omega
    have h₂ := ih (by omega)
    simp [spentUnits, sharpCover, h₁] at h₂ ⊢
    rw [h₂]
    rfl

/-- With W = 12*4^t+4 the finite sum on the stage-(t+s) grid is exactly
    W*(4^s-1)/3. Its physical length therefore approaches
    W/(48*4^t) = 1/4 + 1/(12*4^t), with error W/(48*4^(t+s)). -/
theorem sharp_sum_exact (f : Nat → RealName) (t s : Nat) :
    let w := 12*(4:Int)^t+4
    3*spentUnits (sharpCover f t) (t+s)+w = w*4^s := by
  dsimp only
  induction s with
  | zero => simp [spent_before f t t (Nat.le_refl t)]
  | succ s ih =>
    change 3*(4*spentUnits (sharpCover f t) (t+s) + Box.total (sharpCover f t (t+s))) + _ = _
    rw [sharp_batch_width, Int.pow_succ, ← Int.mul_assoc]
    omega

theorem sharp_union_bound (f : Nat → RealName) (t s : Nat) :
    let w := 12*(4:Int)^t+4
    3*unionUnits (sharpCover f t) (t+s)+w ≤ w*4^s := by
  have hs := sharp_sum_exact f t s
  have hu := unionUnits_le_spent (sharpCover f t) (t+s)
  dsimp only at hs ⊢
  omega

/-- A single outer-length certificate for the actual real-centered union.
    For every extra precision t, the entire union has a rational cover with
    total length 1/4 + 1/(12*4^t). The identity for every finite prefix gives
    the convergence modulus as well as the bound. -/
theorem burns_outer_budget (f : Nat → RealName) (t : Nat) :
    ∃ c : Cover,
      (∀ i x, burnsInterval f i x → InUnion x c) ∧
      (∀ j, j < t → c j = []) ∧
      (∀ s : Nat, 3 * spentUnits c (t+s) = (12*(4:Int)^t+4) * (4^s-1)) := by
  refine ⟨sharpCover f t, sharpCover_contains f t, ?_, ?_⟩
  · intro j hj
    simp [sharpCover, hj]
  · intro s
    have h := sharp_sum_exact f t s
    dsimp only at h
    rw [Int.mul_sub, Int.mul_one]
    omega

/-! ## The cardinality conclusion from the two length inequalities -/

theorem first_outer_cover_small (f : Nat → RealName) : Admissible (sharpCover f 0) := by
  intro b
  have h := sharp_batch_width f 0 b
  simp only [Nat.zero_add, Int.pow_zero] at h
  change Box.total (sharpCover f 0 b) ≤ 32
  omega

/-- With no extra digits the rational outer cover already has length at most 1/3. -/
theorem first_outer_length_upper (f : Nat → RealName) (s : Nat) :
    3*(unionLength (sharpCover f 0) (first_outer_cover_small f)).q s ≤ (4:Int)^s := by
  have h := sharp_union_bound f 0 s
  simp only [Nat.zero_add, Int.pow_zero] at h
  change 3 * (unionUnits (sharpCover f 0) s / 16) ≤ (4:Int)^s
  omega

/-- Burns's contradiction through the two length theorems, using ε = 1/4.
    A putative enumeration covers by the original balls. Their rational
    enlargement then covers [0,1], forcing its length to be both 1 and ≤ 1/3. -/
theorem no_enumeration_by_length (f : Nat → RealName) :
    ¬ (∀ x : RealName, x.InUnit → ∃ n, x.Same (f n)) := by
  intro listsAll
  have covers (x : RealName) (hx : x.InUnit) : InUnion x (sharpCover f 0) := by
    obtain ⟨n, same⟩ := listsAll x hx
    have mem := (inOpenBallAt_congr (RealName.same_symm same)
      (RealName.same_refl (f n)) (n/2+3) (burnsRadius n)).mp (burns_center_mem f n)
    exact sharpCover_contains f 0 n x mem
  have same := pointwise_cover_length_one (sharpCover f 0) 0
    (fun b _ => first_outer_cover_small f b) covers
  have lower := (same 2).2
  have upper := first_outer_length_upper f 2
  change 16 ≤ unionUnits (sharpCover f 0) 2 / 16 + 8 at lower
  change 3*(unionUnits (sharpCover f 0) 2 / 16) ≤ 16 at upper
  omega

#print axioms unionLength_le_sum
#print axioms pointwise_cover_length_one
#print axioms no_small_full_cover_by_length
#print axioms burns_outer_budget
#print axioms burns_misses_union
#print axioms uncountable_unit_interval
#print axioms no_enumeration_by_length

end ConstructiveLength
