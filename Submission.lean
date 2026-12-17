/-
Exact DFT, loglogpow:5/2+ with a smaller explicit remainder.

Luka Spinoti (@LSpinoti) is the author of the proof of the refined
bound in Race.refined and the comparison in Race.strict. OpenAI Codex
generated the revised recurrence argument, Lean proofs and checks.

Derived from Halit Ziya KARTAL's v9 prelogception2 submission, including the
algorithm, the original 5/2+ theorem, and the reduction to OpenAI's exact RAM.
https://github.com/bigospeedrun/verifier/tree/d618465480b544b68a06073c71b26d2d83210803/submissions/dft/halitziyakartal-halitziyav9-prelogception2
Upstream attribution, licenses and contributions are recorded in
Submission/texts/credits.lean and the original file headers.

The proof uses the new budget in Submission.Dyadic, the revised recurrence in
Submission.Q64Invoice, and its analysis in Submission.Envelope and
Submission.FivePrograms. Race.bound is the verifier's coarser endpoint.
-/
import Submission.Q64Install

open OAI.PowerSaving Filter Asymptotics
open Pro9.B10 DFTRefinement

/-- The new majorant is little-o of the old v9 majorant. -/
theorem Race.strict (c : ℝ) (hc : 5 / (4 * Real.log 2) < c) :
    DFTRefinement.envelope c =o[atTop] Pro9.Rate.sharp :=
  LineWalsh.compare_sharp c hc

/-- The same program and work bound work for every c above the threshold. -/
theorem Race.refined :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ c : ℝ, 5 / (4 * Real.log 2) < c →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2) *
            Real.exp (c * Real.log (Real.log (Real.log (Real.log (n : ℝ)))) ^ 2)) := by
  obtain ⟨o, s, a, b, h, _⟩ := Q64.programs.1
  refine ⟨o, s, _, h, fun c hc => ?_⟩
  exact LineWalsh.total_refined (N:=id) (fun n => ⟨le_rfl,by change n ≤ 2*n; omega⟩) a b c hc

theorem Race.refinedConvolution :
    ∃ order solve W, ConvProgram order solve W ∧
      ∀ c : ℝ, 5 / (4 * Real.log 2) < c →
        (fun n : ℕ => (W n : ℝ)) =O[atTop] DFTRefinement.envelope c := by
  obtain ⟨o, s, a, b, h, _⟩ := Q64.programs.2
  refine ⟨o, s, _, h, fun c hc => ?_⟩
  exact LineWalsh.total_refined (N:=RAM.Bench.convLen) (fun n => by unfold RAM.Bench.convLen; omega) a b c hc

/-- The comparison holds even against arbitrarily small positive rate constants. -/
theorem Race.beatsRate :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ C : ℝ, 0 < C →
        (fun n : ℕ => (W n : ℝ)) =o[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.exp (C * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨o, s, W, h, rate⟩ := Race.refined
  have hc : lead < lead + 1 := by linarith
  refine ⟨o, s, W, h, fun C hC => ?_⟩
  exact ((rate _ hc).trans_isLittleO (Race.strict _ hc)).trans_isBigO
    (Pro9.Rate.sharp_to_five.trans (Pro9.Rate.powerFive_to_score hC))

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2 + e)) := by
  obtain ⟨o, s, W, h, rate⟩ := Race.refined
  have hc : lead < lead + 1 := by linarith
  refine ⟨o, s, W, h, fun e he => ?_⟩
  exact ((rate _ hc).trans_isLittleO (Race.strict _ hc)).isBigO.trans
    (Pro9.Rate.sharp_to_power e he)
