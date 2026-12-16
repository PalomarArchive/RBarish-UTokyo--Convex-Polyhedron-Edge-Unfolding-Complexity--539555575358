module

public import ConvexUnfolding.Nets.TheoremT.ExteriorNegativeRejection
public import ConvexUnfolding.Nets.TheoremT.ExteriorZRejectedContact
public import ConvexUnfolding.Nets.TheoremT.ExteriorIneligibleRejection
public import ConvexUnfolding.Nets.Fibers.ForwardUa

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every failed exterior state has a paid obstruction or a literal zero compiled row
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.ExteriorOverlap
open ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

open ConvexUnfolding.SectionK.ExteriorX1

set_option maxRecDepth 6000 in
theorem forward_rejection_or_zero (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hx1 : Ext.x1 coeffHeight x e=false) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    (∃ i j, i<CT.trF (Labels.mesh x) m ∧ j<CT.trF (Labels.mesh x) m ∧ i≠j ∧
      Rejection Lay V i j (sideGap x) (rowGap x)) ∨
    (∃ (o : SectionD.BinarySourceAssembly.Output), Con.reference coeffHeight x=some o ∧
      Eligible (refP o) (srcN x) e ∧ ∃ f g r, IsRow (refP o) (srcN x) e f g r ∧
        rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r=0) := by
  obtain ⟨o,q,U,href,_,_,_,_⟩ := hD.2
  by_cases hel : Eligible (refP o) (srcN x) e
  · have hx1' : x1Of (refP o) (refH o) nuC circumC (srcN x) e=false := by
      exact (reference_x1_value x e o href).symm.trans hx1
    obtain ⟨f,g,hf,hg,ha,hb,hr⟩ := eligible_rejection_cases _ _ _ _ _ (Val.srcN_pos x src hfwd.1) e
      (actual_footprint coeffHeight x src hfwd.1 o href) hfwd.2.1 hel hx1'
    rcases hr with ⟨r,hr,hz⟩|hneg
    · exact Or.inr ⟨o,href,hel,f,g,r,hr,hz⟩
    · exact Or.inl (forward_negative_rejection x src e σ β hfwd X Lay V C Γ hD o href hel f g hf hg ha hb hneg)
  · exact Or.inl (ineligible_rejection x src e σ β hfwd X Lay V C Γ hD o href hel)

theorem paid_rejection_of_nonzero_rows
    (hZ : ∀ x src, BinarySource.parse x=some src → NoZeroRow x) :
    SectionJ.Fib.Lemma72RejRef (Ext.x1 coeffHeight) sideGap rowGap := by
  intro x src e σ β hfwd X Lay V C Γ hD hx1
  rcases forward_rejection_or_zero x src e σ β hfwd X Lay V C Γ hD hx1 with h|⟨o,href,hel,f,g,r,hr,hz⟩
  · exact h
  · obtain ⟨o0,ho0,_⟩ := Con.preliminary_isSome x src hfwd.1
    have hd := hfwd.2.1
    have hlen : e.length=2697 := by
      apply Classical.byContradiction; intro hn
      exact Bool.false_ne_true ((Ext.decode_length _ _ hn) ▸ hd)
    have hcontacts := (twoPasses coeffHeight x o0 o ho0 href e hlen hd).1
    unfold Eligible at hel
    unfold IsRow at hr
    rw [hcontacts] at hel hr
    have he := SectionK.ReliefPackets.zero_forces_coeff_zero x src hfwd.1
      (SectionK.ReliefPackets.stateRowBound_valid x src hfwd.1)
      ((diagonalForm_iff_noCross x).mpr (SectionK.ReliefPackets.noCross_valid x src hfwd.1)) o0 o ho0 href e hlen hd hel f g r hr hz
    rcases hZ x src hfwd.1 o0 ho0 e hlen hd hel f g r hr with hc|⟨a,ha,hn⟩
    · exact False.elim (hc he.1)
    · exact False.elim (hn (he.2 a ha))

#print axioms paid_rejection_of_nonzero_rows
#print axioms forward_rejection_or_zero
end
end ConvexUnfolding.SectionK.ExteriorSAT
