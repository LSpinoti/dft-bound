import LeanChecker

#eval do
  for name in [`Submission.RAM, `Submission.EngineCost, `Submission.Goal,
               `Submission.ConvolutionGoal, `Submission.CostCalculus,
               `Submission.BinaryLayout, `Submission.WeightedAdjacencyClosed,
               `Submission.WorkModulus, `Submission.JointRate,
               `Submission.GroupPrefix, `Submission.OuterPackedGroupsCompile,
               `Submission.SparseWalsh, `Submission.DFTPrograms, `Submission.SpinPlan,
               `Submission.BareChoosePaid, `Submission.BareRadial,
               `Submission.Dyadic, `Submission.Q64Invoice, `Submission.Envelope,
               `Submission.FivePrograms, `Submission.Q64Install, `Submission] do
    replayFromImports name
    IO.println s!"Replayed {name}"
