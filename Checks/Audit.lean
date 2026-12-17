import Submission

open OAI.PowerSaving Filter Asymptotics

example :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((5 : ℝ) / 2 + e)) := Race.bound

#print axioms Race.bound
#print axioms Race.refined
#print axioms Race.strict
#print axioms Race.refinedConvolution
#print axioms Race.beatsRate
