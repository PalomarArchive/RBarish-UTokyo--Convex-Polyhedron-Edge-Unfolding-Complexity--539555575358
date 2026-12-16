module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPairDecisions
public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalOverlap

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Complete U(a) witnesses for ineligible exterior states
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorOverlap

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionK.ExteriorX1

theorem ineligible_rejection (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (he : ¬Eligible (refP o) (srcN x) e) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ i j, i<CT.trF (Labels.mesh x) m ∧ j<CT.trF (Labels.mesh x) m ∧ i≠j ∧
      FwdK.Rejection Lay V i j (sideGap x) (rowGap x) := by
  obtain ⟨f,g,hf,hg,ha,hb,ho⟩ := ineligible_overlap _ _ _ he
  have hn : f≠g := fun h => Bool.false_ne_true (ha.symm.trans ((congrArg (inBOf (srcN x) e) h).trans hb))
  exact forward_overlap_rejection x src e σ β hfwd X Lay V C Γ hD o href f g hf hg hn ho

#print axioms ineligible_rejection
end ConvexUnfolding.SectionK.ExteriorOverlap
