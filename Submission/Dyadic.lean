import Submission.JointRate
import Mathlib.Data.Nat.Sqrt

/-!
A dyadic majorant for the Walsh recurrence in Kartal's v9 DFT construction.
If y is the bit length of the parent width and t = floor(log₂ y), then a
child with bit length z has z² ≤ 9245 y (t+1). Subtracting floor(log₂ t)
and a constant from t makes this into an exact halving at large t.
The charge for each lost level is five times its index plus a slowly
growing allowance for any fixed multiplicative constant.
-/

namespace DFTRefinement
open Filter

abbrev lg (n : ℕ) := Nat.log 2 n
def adjusted (t : ℕ) := t - lg t - 24
def band (t : ℕ) := lg (adjusted t)
def budget (l : ℕ) := 5*l*(l+1)/2 + l*lg l
def surcharge (t : ℕ) := min (Nat.sqrt t) (budget (band t))

lemma adjusted_mono : Monotone adjusted := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases e : n = 0
  · simp [adjusted, e]
  have h : lg (n+1) ≤ lg n + 1 := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) e]
    exact Nat.log_mono_right (by omega)
  unfold adjusted
  omega

lemma band_mono : Monotone band := Nat.log_monotone.comp adjusted_mono

lemma budget_mono : Monotone budget := by
  intro n m h
  have u : lg n ≤ lg m := Nat.log_mono_right h
  unfold budget
  gcongr

lemma surcharge_mono : Monotone surcharge := by
  intro n m h
  exact min_le_min (Nat.sqrt_le_sqrt h) (budget_mono (band_mono h))

lemma adjusted_large (hlog : Tendsto lg atTop atTop)
    (growth : ∀ C d : ℕ, ∀ᶠ k : ℕ in atTop, C*(k+1)^d ≤ 2^k) :
    ∀ᶠ t : ℕ in atTop, t+1 ≤ 2*adjusted t ∧ budget (band t) ≤ Nat.sqrt t := by
  filter_upwards [hlog.eventually (growth 64 4), eventually_gt_atTop (0:ℕ)] with t h ht
  have b := h.trans (Nat.pow_log_le_self _ ht.ne')
  have hlin := (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (Nat.succ_pos (lg t))
    (by decide : 1 ≤ 4))).trans b
  rw [pow_one] at hlin
  refine ⟨by unfold adjusted; omega, Nat.le_sqrt'.mpr ?_⟩
  have upper : budget (band t) ≤ 8*(lg t + 1)^2 := by
    have small : band t ≤ lg t := Nat.log_mono_right (by unfold adjusted; omega)
    apply (budget_mono small).trans
    unfold budget
    have a := Nat.mul_le_mul_left (lg t) (Nat.log_le_self 2 (lg t))
    change lg t * lg (lg t) ≤ _ at a
    have d := Nat.div_le_self (5 * lg t * (lg t + 1)) 2
    nlinarith
  exact (Nat.pow_le_pow_left upper 2).trans (by convert b using 1; ring)

lemma child_halves {t s : ℕ} (ht : t+1 ≤ 2*adjusted t)
    (hs : 2*s ≤ t + lg t + 16) : 2*adjusted s ≤ adjusted t := by
  by_cases small : 4*s ≤ t
  · have h : adjusted s ≤ s := by unfold adjusted; omega
    omega
  have h : s ≠ 0 := by omega
  have close : lg t ≤ lg s + 2 := by
    have q := Nat.log_mono_right (b := 2) (show t ≤ s * 2 * 2 by omega)
    rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) h] at q
    exact q
  unfold adjusted at *
  omega

lemma child_band {t s : ℕ} (ht : t+1 ≤ 2*adjusted t) (large : 1 ≤ band t)
    (hs : 2*s ≤ t + lg t + 16) : band s + 1 ≤ band t := by
  by_cases h : adjusted s = 0
  · simpa [band, h, lg] using large
  have x := Nat.log_mono_right (b := 2) (child_halves ht hs)
  rw [mul_comm, Nat.log_mul_base (by decide) h] at x
  exact x

lemma budget_step (l : ℕ) :
    budget l + 5*(l+1) + lg (l+1) ≤ budget (l+1) := by
  have h := Nat.mul_le_mul_left l (Nat.log_mono_right (b:=2) (Nat.le_succ l))
  rw [Nat.succ_eq_add_one] at h
  unfold budget lg
  ring_nf at h ⊢
  omega

lemma budget_gap {p q : ℕ} (h : q+1 ≤ p) :
    budget q + 5*p + lg p ≤ budget p := by
  cases p with
  | zero => omega
  | succ l =>
    exact (Nat.add_le_add_right (Nat.add_le_add_right (budget_mono
      (Nat.le_of_succ_le_succ h)) _) _).trans (budget_step l)

lemma child_log {y z : ℕ} (h : z^2 ≤ 9245*y*(lg y + 1)) :
    2*lg z ≤ lg y + lg (lg y) + 16 := by
  by_cases hz : z = 0
  · simp [hz, lg]
  have a : y ≤ 2*2^lg y := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have b : lg y + 1 ≤ 2*2^lg (lg y) := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 2, pow_mul]
  calc
    _ ≤ z^2 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hz) _
    _ ≤ _ := h
    _ ≤ 9245*(2*2^lg y)*(2*2^lg (lg y)) := by gcongr
    _ = (2^lg y * 2^lg (lg y)) * (9245*4) := by ring
    _ ≤ _ := by rw [pow_add, pow_add]; exact Nat.mul_le_mul_left _ (by decide)

theorem absorbs_step (hlog : Tendsto lg atTop atTop)
    (growth : ∀ C d : ℕ, ∀ᶠ k : ℕ in atTop, C*(k+1)^d ≤ 2^k) (C : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ z : ℕ, z^2 ≤ 9245*y*(lg y+1) →
      C*(lg y+1)^5*2^surcharge (lg z) ≤ 2^surcharge (lg y) := by
  have ev := adjusted_large hlog growth
  have grow : Tendsto adjusted atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [ev, eventually_ge_atTop (2*n)] with t h g
    omega
  have bigger : Tendsto band atTop atTop := hlog.comp grow
  filter_upwards [hlog.eventually ev, (bigger.comp hlog).eventually_ge_atTop 1,
    (hlog.comp (bigger.comp hlog)).eventually_ge_atTop (C*2^10)] with y e p m
  intro z hz
  let t := lg y
  let l := band t
  have lp : 1 ≤ l := p
  have lm : C*2^10 ≤ lg l := m
  have gap := budget_gap (child_band e.1 lp (child_log hz))
  have size : t+1 ≤ 2^(l+2) := by
    apply e.1.trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by decide) (adjusted t)).le
  have room : C*2^10 ≤ 2^lg l := lm.trans Nat.lt_two_pow_self.le
  have save : surcharge (lg z) + 5*l + lg l ≤ surcharge t := by
    unfold surcharge
    rw [min_eq_right e.2]
    exact (Nat.add_le_add_right (Nat.add_le_add_right (min_le_right _ _) _) _).trans gap
  calc
    _ ≤ C*(2^(l+2))^5*2^surcharge (lg z) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
    _ = 2^surcharge (lg z) * 2^(5*l) * (C*2^10) := by
      rw [pow_add, mul_pow, mul_comm 5 l, pow_mul]
      ring
    _ ≤ 2^surcharge (lg z) * 2^(5*l) * 2^lg l := Nat.mul_le_mul_left _ room
    _ ≤ _ := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) save

end DFTRefinement
