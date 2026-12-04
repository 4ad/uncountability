import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Tactic
import ConstructiveLength

/-!
# Bridge from `ConstructiveLength.RealName` to Mathlib's `ℝ`

`ConstructiveLength.lean` proves uncountability for a hand-built model of the
real numbers: nested dyadic intervals (`RealName`) with `Same` as equality.
This file shows that the model is the real numbers, so that nobody has to take
the meaning of those definitions on trust.

* `RealName.toReal` sends a name to the real number its intervals enclose.
* `RealName.toReal_surjective`: every real number has a name.
* `RealName.same_iff_toReal_eq`: `Same` is equality of real numbers.
* `RealName.apart_iff_toReal_ne`: `Apart` is inequality of real numbers.
* `RealName.inUnit_iff_toReal_mem`: `InUnit` is membership in `[0,1]`.

The two headline theorems then transfer to statements that mention only
Mathlib's `ℝ`:

* `exists_mem_Icc_forall_ne`, `not_countable_Icc` and `not_countable_real`,
  from `uncountable_unit_interval`;
* `not_Icc_subset_range_by_length`, from `no_enumeration_by_length`.

This file is classical, and is meant to be: Mathlib's `ℝ` is classical, and
the final `#print axioms` lines show `Classical.choice`. Its job is to pin
down what the definitions mean, not to be constructive. The constructive
content stays in `ConstructiveLength.lean`.

Not bridged: Burns's intervals (`burnsInterval`) and the length of a cover
(`unionLengthFrom`) are not related here to open balls in `ℝ` or to Lebesgue
measure. Neither appears in the statements above.

Checked with Lean 4.33.0 and Mathlib v4.33.0.
-/

noncomputable section

namespace ConstructiveLength
namespace RealName

private theorem four_pow_pos (n : ℕ) : (0:ℝ) < 4 ^ n := by positivity

/-- If `s` exceeds `t` by at most `C / 4ⁿ` for every `n`, then `s ≤ t`. -/
private theorem le_of_forall_scaled {s t C : ℝ}
    (h : ∀ n : ℕ, s * 4 ^ n ≤ t * 4 ^ n + C) : s ≤ t := by
  by_contra hlt
  have hpos : 0 < s - t := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / (s - t)) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hpos] at hn
  linarith [h n]

/-! ## The real number named by a `RealName` -/

/-- Left endpoint of the level-`n` interval, as a real number. -/
def lower (x : RealName) (n : ℕ) : ℝ := (x.lo n : ℝ) / 4 ^ n

/-- Right endpoint of the level-`n` interval, as a real number. -/
def upper (x : RealName) (n : ℕ) : ℝ := ((x.lo n : ℝ) + 2) / 4 ^ n

theorem lower_mono (x : RealName) : Monotone x.lower := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h : (4 * x.lo n : ℝ) ≤ x.lo (n + 1) := by exact_mod_cast x.nestedL n
  unfold lower
  rw [div_le_div_iff₀ (four_pow_pos n) (four_pow_pos (n + 1)), pow_succ]
  have := mul_le_mul_of_nonneg_right h (four_pow_pos n).le
  linarith

theorem upper_anti (x : RealName) : Antitone x.upper := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h : (x.lo (n + 1) : ℝ) ≤ 4 * x.lo n + 6 := by exact_mod_cast x.nestedR n
  unfold upper
  rw [div_le_div_iff₀ (four_pow_pos (n + 1)) (four_pow_pos n), pow_succ]
  have := mul_le_mul_of_nonneg_right h (four_pow_pos n).le
  linarith

theorem lower_le_upper (x : RealName) (m n : ℕ) : x.lower m ≤ x.upper n := by
  have mid : x.lower (max m n) ≤ x.upper (max m n) := by
    have : (0:ℝ) < 2 / 4 ^ max m n := by positivity
    unfold lower upper
    rw [add_div]
    linarith
  exact (x.lower_mono (le_max_left m n)).trans (mid.trans (x.upper_anti (le_max_right m n)))

/-- The real number named by `x`: the supremum of the left endpoints. -/
def toReal (x : RealName) : ℝ := ⨆ n, x.lower n

theorem lower_le_toReal (x : RealName) (n : ℕ) : x.lower n ≤ x.toReal :=
  le_ciSup ⟨x.upper 0, by rintro _ ⟨m, rfl⟩; exact x.lower_le_upper m 0⟩ n

theorem toReal_le_upper (x : RealName) (n : ℕ) : x.toReal ≤ x.upper n :=
  ciSup_le fun m => x.lower_le_upper m n

/-- The named real lies in every interval of the name: left endpoint. -/
theorem lo_le_toReal_mul (x : RealName) (n : ℕ) : (x.lo n : ℝ) ≤ x.toReal * 4 ^ n :=
  (div_le_iff₀ (four_pow_pos n)).mp (x.lower_le_toReal n)

/-- The named real lies in every interval of the name: right endpoint. -/
theorem toReal_mul_le_lo_add_two (x : RealName) (n : ℕ) :
    x.toReal * 4 ^ n ≤ x.lo n + 2 :=
  (le_div_iff₀ (four_pow_pos n)).mp (x.toReal_le_upper n)

/-! ## `Same`, `Apart` and `InUnit` are the usual notions -/

/-- `Same` is equality of the named real numbers. -/
theorem same_iff_toReal_eq (x y : RealName) : x.Same y ↔ x.toReal = y.toReal := by
  have key : ∀ x y : RealName, x.Same y → x.toReal ≤ y.toReal := by
    intro x y h
    refine le_of_forall_scaled (C := 4) fun n => ?_
    have h1 : (x.lo n : ℝ) ≤ y.lo n + 2 := by exact_mod_cast (h n).1
    linarith [x.toReal_mul_le_lo_add_two n, y.lo_le_toReal_mul n]
  constructor
  · intro h
    exact le_antisymm (key x y h) (key y x (same_symm h))
  · intro h n
    have hx₁ := x.lo_le_toReal_mul n
    have hx₂ := x.toReal_mul_le_lo_add_two n
    have hy₁ := y.lo_le_toReal_mul n
    have hy₂ := y.toReal_mul_le_lo_add_two n
    rw [h] at hx₁ hx₂
    constructor
    · have : (x.lo n : ℝ) ≤ y.lo n + 2 := by linarith
      exact_mod_cast this
    · have : (y.lo n : ℝ) ≤ x.lo n + 2 := by linarith
      exact_mod_cast this

/-- `Apart` is inequality of the named real numbers. -/
theorem apart_iff_toReal_ne (x y : RealName) : x.Apart y ↔ x.toReal ≠ y.toReal := by
  rw [Ne, ← same_iff_toReal_eq, same_iff_not_apart, not_not]

/-- `InUnit` is membership of the named real number in `[0,1]`. -/
theorem inUnit_iff_toReal_mem (x : RealName) :
    x.InUnit ↔ x.toReal ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · intro h
    constructor
    · refine le_of_forall_scaled (C := 2) fun n => ?_
      have h1 : (0:ℝ) ≤ x.lo n + 2 := by exact_mod_cast (h n).1
      linarith [x.lo_le_toReal_mul n]
    · refine le_of_forall_scaled (C := 2) fun n => ?_
      have h2 : (x.lo n : ℝ) ≤ 4 ^ n := by exact_mod_cast (h n).2
      linarith [x.toReal_mul_le_lo_add_two n]
  · rintro ⟨h0, h1⟩ n
    have hp := four_pow_pos n
    constructor
    · have : (0:ℝ) ≤ x.lo n + 2 :=
        (mul_nonneg h0 hp.le).trans (x.toReal_mul_le_lo_add_two n)
      exact_mod_cast this
    · have : (x.lo n : ℝ) ≤ 4 ^ n :=
        (x.lo_le_toReal_mul n).trans (by nlinarith)
      exact_mod_cast this

/-! ## Every real number has a name -/

/-- A name for the real number `r`: at level `n`, the interval
    `[⌊r·4ⁿ⌋ - 1, ⌊r·4ⁿ⌋ + 1] / 4ⁿ`. -/
def ofReal (r : ℝ) : RealName where
  lo n := ⌊r * 4 ^ n⌋ - 1
  nestedL n := by
    have h : 4 * ⌊r * 4 ^ n⌋ ≤ ⌊r * 4 ^ (n + 1)⌋ := by
      rw [Int.le_floor]
      push_cast
      have := Int.floor_le (r * 4 ^ n)
      rw [pow_succ]
      linarith
    show 4 * (⌊r * 4 ^ n⌋ - 1) ≤ ⌊r * 4 ^ (n + 1)⌋ - 1
    omega
  nestedR n := by
    have h : ⌊r * 4 ^ (n + 1)⌋ < 4 * ⌊r * 4 ^ n⌋ + 4 := by
      rw [Int.floor_lt]
      push_cast
      have := Int.lt_floor_add_one (r * 4 ^ n)
      rw [pow_succ]
      linarith
    show ⌊r * 4 ^ (n + 1)⌋ - 1 ≤ 4 * (⌊r * 4 ^ n⌋ - 1) + 6
    omega

theorem ofReal_lo (r : ℝ) (n : ℕ) : (ofReal r).lo n = ⌊r * 4 ^ n⌋ - 1 := rfl

/-- The name `ofReal r` names `r`. -/
theorem toReal_ofReal (r : ℝ) : (ofReal r).toReal = r := by
  apply le_antisymm
  · refine le_of_forall_scaled (C := 2) fun n => ?_
    have h1 := (ofReal r).toReal_mul_le_lo_add_two n
    have h2 := Int.floor_le (r * 4 ^ n)
    rw [ofReal_lo] at h1
    push_cast at h1
    linarith
  · refine le_of_forall_scaled (C := 2) fun n => ?_
    have h1 := (ofReal r).lo_le_toReal_mul n
    have h2 := Int.lt_floor_add_one (r * 4 ^ n)
    rw [ofReal_lo] at h1
    push_cast at h1
    linarith

/-- Every real number has a name. -/
theorem toReal_surjective : Function.Surjective toReal :=
  fun r => ⟨ofReal r, toReal_ofReal r⟩

end RealName

open RealName

/-! ## The headline theorems, stated for Mathlib's `ℝ` -/

/-- Every sequence of real numbers misses a point of `[0,1]`.
    Transferred from `uncountable_unit_interval`. -/
theorem exists_mem_Icc_forall_ne (g : ℕ → ℝ) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∀ n, r ≠ g n := by
  obtain ⟨x, hx, hapart⟩ := uncountable_unit_interval fun n => ofReal (g n)
  refine ⟨x.toReal, (inUnit_iff_toReal_mem x).mp hx, fun n => ?_⟩
  have h := (apart_iff_toReal_ne x (ofReal (g n))).mp (hapart n)
  rwa [toReal_ofReal] at h

/-- The unit interval of Mathlib's real numbers is not countable. -/
theorem not_countable_Icc : ¬ (Set.Icc (0:ℝ) 1).Countable := by
  intro hc
  obtain ⟨g, hg⟩ := hc.exists_eq_range ⟨0, by simp⟩
  obtain ⟨r, hr, hne⟩ := exists_mem_Icc_forall_ne g
  rw [hg] at hr
  obtain ⟨n, hn⟩ := hr
  exact hne n hn.symm

/-- Mathlib's real numbers are not countable. -/
theorem not_countable_real : ¬ Countable ℝ := fun _ =>
  not_countable_Icc (Set.to_countable _)

/-- No sequence of real numbers hits every point of `[0,1]`.
    Transferred from `no_enumeration_by_length`, the theorem that follows
    Burns's two length inequalities. -/
theorem not_Icc_subset_range_by_length (g : ℕ → ℝ) :
    ¬ Set.Icc (0:ℝ) 1 ⊆ Set.range g := by
  intro hsub
  refine no_enumeration_by_length (fun n => ofReal (g n)) fun x hx => ?_
  obtain ⟨n, hn⟩ := hsub ((inUnit_iff_toReal_mem x).mp hx)
  exact ⟨n, (same_iff_toReal_eq _ _).mpr (by rw [toReal_ofReal, hn])⟩

#print axioms RealName.toReal_surjective
#print axioms RealName.same_iff_toReal_eq
#print axioms RealName.inUnit_iff_toReal_mem
#print axioms not_countable_Icc
#print axioms not_countable_real
#print axioms not_Icc_subset_range_by_length

end ConstructiveLength
