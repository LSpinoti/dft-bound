import Submission.Dyadic
import Submission.DFTPrograms

/-!
Pass from the discrete dyadic bound to a natural-log envelope. The factor 1/2
in the exponent comes from the square root in the per-entry Walsh price.
-/
namespace DFTRefinement
open Filter Real Asymptotics OAI.PowerSaving.Timing
noncomputable section

def lead : ℝ := 5 / (4 * log 2)
def log₃ (n : ℕ) := log (logLogN n)
def log₄ (n : ℕ) := log (log₃ n)
def envelope (c : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ) * sqrt (logN n) * (logLogN n)^(5/2:ℝ) * exp (c * log₄ n ^ 2)

lemma lead_pos : 0 < lead := by
  have h : 0 < log 2 := by linarith [log2_min]
  unfold lead
  positivity

lemma log₃_tendsto : Tendsto log₃ atTop atTop := tendsto_log_atTop.comp logLogN_tendsto
lemma log₄_tendsto : Tendsto log₄ atTop atTop := tendsto_log_atTop.comp log₃_tendsto

private def levels (r : ℝ) := (log 3 + r) / log 2
private def cost (u : ℝ) := 5/2*u*(u+1) + u*(log u / log 2)

private lemma log_two_pos : 0 < log 2 := by linarith [log2_min]

private lemma levels_growth : Tendsto levels atTop atTop := by
  apply Tendsto.atTop_div_const log_two_pos
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro r
  exact le_add_of_nonneg_left (log_nonneg (by norm_num))

private lemma limit :
    Tendsto (fun r => cost (levels r) * log 2 / 2 / r^2) atTop (nhds lead) := by
  have tiny (a : ℝ) : Tendsto (fun r : ℝ => a/r) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ratio : Tendsto (fun r => levels r / r) atTop (nhds (1/log 2)) := by
    have h := ((tiny (log 3)).add (tendsto_const_nhds (x:=(1:ℝ)))).div_const (log 2)
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    dsimp only [levels]
    have := log_two_pos
    field_simp
  have tail : Tendsto (fun r => log (levels r) / r) atTop (nhds 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp levels_growth).mul ratio
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [levels_growth.eventually_gt_atTop 0] with r hr
    simp only [Function.comp_apply,id]
    field_simp
  have h := ((((ratio.const_mul (5/2)).mul (ratio.add (tiny 1))).add
    (ratio.mul (tail.div_const (log 2)))).mul_const (log 2)).div_const 2
  have h₂ := log_two_pos
  convert h using 2
  · unfold cost
    ring
  · unfold lead
    field_simp
    ring

private lemma lg_le {m : ℕ} {v : ℝ} (hm : (m:ℝ) ≤ v) (hv : 1 ≤ v) :
    (lg m : ℝ) ≤ log v / log 2 := by
  apply (le_div_iff₀ log_two_pos).mpr
  by_cases h : m = 0
  · simpa [h, lg] using log_nonneg hv
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity)
    ((show (2:ℝ)^lg m ≤ (m:ℝ) by exact_mod_cast Nat.pow_log_le_self 2 h).trans hm)

private lemma cost_bound {z : ℕ} {x : ℝ} (hx : 1 ≤ x) (hz : (z:ℝ) ≤ 3*x)
    (large : 1 ≤ levels (log x)) : (surcharge z : ℝ) ≤ cost (levels (log x)) := by
  let u := levels (log x)
  let l := band z
  have t : (l:ℝ) ≤ u := by
    have step : (adjusted z:ℝ) ≤ 3*x :=
      (show (adjusted z:ℝ) ≤ (z:ℝ) by exact_mod_cast (by unfold adjusted; omega : adjusted z ≤ z)).trans hz
    have e := lg_le step (by linarith)
    rw [log_mul (by norm_num) (by linarith)] at e
    exact e
  have a : (lg l:ℝ) ≤ log u / log 2 := lg_le t large
  have b : ((5*l*(l+1)/2:ℕ):ℝ) ≤ 5/2*(l:ℝ)*(l+1) := by
    have h : ((5*l*(l+1)/2:ℕ):ℝ)*2 ≤ 5*(l:ℝ)*(l+1) := by
      exact_mod_cast Nat.div_mul_le_self (5*l*(l+1)) 2
    linarith
  have v : surcharge z ≤ budget l := min_le_right _ _
  refine (Nat.cast_le.mpr v).trans ?_
  change ((5*l*(l+1)/2 + l*lg l : ℕ):ℝ) ≤ cost u
  rw [Nat.cast_add, Nat.cast_mul l]
  unfold cost
  apply add_le_add (b.trans ?_) (mul_le_mul t a (Nat.cast_nonneg _) (by exact (Nat.cast_nonneg l).trans t))
  gcongr

theorem rate_limit {c : ℝ} (hc : lead < c) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ, (z:ℝ) ≤ 3*log₃ n →
      (2:ℝ)^surcharge z ≤ exp (c * (log₄ n)^2)^2 := by
  filter_upwards [log₃_tendsto.eventually_ge_atTop 1,
    (levels_growth.comp log₄_tendsto).eventually_ge_atTop 1,
    log₄_tendsto.eventually_gt_atTop 0,
    log₄_tendsto.eventually (limit.eventually_lt_const hc)] with n hx hu hr small
  intro z hz
  have cap : cost (levels (log₄ n)) * log 2 / 2 < c * log₄ n ^ 2 :=
    (div_lt_iff₀ (by positivity : 0 < log₄ n ^ 2)).mp small
  have h := mul_le_mul_of_nonneg_right (cost_bound hx hz hu) log_two_pos.le
  rw [← Real.exp_log (show 0<(2:ℝ)^surcharge z by positivity), Real.log_pow,
    pow_two (exp _), ← Real.exp_add, Real.exp_le_exp]
  change (surcharge z:ℝ) * log 2 ≤ cost (levels (log₄ n)) * log 2 at h
  linarith

end
end DFTRefinement

namespace DFTRefinement
open Filter Real Asymptotics OAI.PowerSaving.Timing
noncomputable section

lemma length_le {n : ℕ} {c : ℝ} (hc : lead < c) (hx : 1 ≤ logN n) (hy : 1 ≤ logLogN n) :
    (n:ℝ) ≤ envelope c n := by
  have h := lead_pos.trans hc
  exact ((le_mul_of_one_le_right (Nat.cast_nonneg n) (Real.one_le_sqrt.mpr hx)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hy (by norm_num)))).trans
      (le_mul_of_one_le_right (by have := zero_le_one.trans hy; positivity)
        (Real.one_le_exp_iff.mpr (by positivity)))

/-- A fixed change in transform length fits in the gap between two exponents. -/
lemma stretch {b c : ℝ} (hb : lead < b) (hbc : b < c) :
    ∀ᶠ n : ℕ in atTop, ∀ N, n ≤ N ∧ N ≤ 2*n → envelope b N ≤ 128*envelope c n := by
  filter_upwards [eventually_gt_atTop (0:ℕ), logN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop 1, log₃_tendsto.eventually_ge_atTop 1,
    log₄_tendsto.eventually_ge_atTop 1, log₄_tendsto.eventually_ge_atTop (3*b/(c-b))]
    with n hn hx hy hz hr ht
  intro N h
  have logStep {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hu : y ≤ 2*x)
      (hl : 1 ≤ Real.log x) :
      Real.log x ≤ Real.log y ∧ Real.log y ≤ 2*Real.log x := by
    have k := Real.log_le_log (hx.trans_le hxy) hu
    rw [Real.log_mul (by norm_num) hx.ne'] at k
    exact ⟨Real.log_le_log hx hxy,
      by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  have hw : (N:ℝ) ≤ 2*n := by exact_mod_cast h.2
  have hx0 : 0 < logN n := one_pos.trans_le hx
  have px := logStep (by exact_mod_cast hn : 0<(n:ℝ)) (by exact_mod_cast h.1) hw hx
  have py := logStep hx0 px.1 px.2 hy
  have hroot : Real.sqrt (logN N) ≤ 2 * Real.sqrt (logN n) := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ)≤2),← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hxN : logN N ≤ 2*logN n := px.2
    linarith
  have hy' : 0 ≤ logLogN N := (zero_le_one.trans hy).trans py.1
  have hy0 : 0 ≤ logLogN n := zero_le_one.trans hy
  have w : (logLogN N)^(5/2:ℝ) ≤ 32*(logLogN n)^(5/2:ℝ) := by
    apply (Real.rpow_le_rpow hy' py.2 (by norm_num : (0:ℝ)≤5/2)).trans
    rw [Real.mul_rpow (by norm_num) hy0]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (5/2:ℝ) ≤ (5:ℕ))).trans (by rw [Real.rpow_natCast]; norm_num)
  have pz : log₃ n ≤ log₃ N ∧ log₃ N ≤ 2*log₃ n :=
    logStep (one_pos.trans_le hy) py.1 py.2 hz
  have p : 0 < log₃ n := one_pos.trans_le hz
  have r : log₄ N ≤ log₄ n + 1 := by
    have j := log_le_log (p.trans_le pz.1) pz.2
    rw [log_mul (by norm_num) p.ne'] at j
    unfold log₄
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have s : 0 ≤ log₄ N := log_nonneg (hz.trans pz.1)
  have pb := lead_pos.trans hb
  have extra : exp (b * log₄ N ^ 2) ≤ exp (c * log₄ n ^ 2) := by
    rw [exp_le_exp]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s r 2) pb.le).trans
    have t := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (sub_pos.mpr hbc)).mp ht) (zero_le_one.trans hr)
    nlinarith [mul_le_mul_of_nonneg_left hr pb.le]
  unfold envelope
  calc
    _ ≤ (2*(n:ℝ))*(2*Real.sqrt (logN n))*(32*(logLogN n)^(5/2:ℝ))*
        exp (c * log₄ n ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul hw hroot (by positivity) (by positivity))
        w (by positivity) (by positivity)) extra (by positivity) (by positivity)
    _ = _ := by ring

end
end DFTRefinement
