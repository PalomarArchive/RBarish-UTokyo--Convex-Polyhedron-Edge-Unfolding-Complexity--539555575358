module
public import ConvexUnfolding.Nets.TheoremT.SourceAxisRecords
public import ConvexUnfolding.Nets.Unfoldings.SourceDoubletActual
public import ConvexUnfolding.Nets.Unfoldings.SourceVertexFan

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All source pairs on one side of the column

The retained root path is a fan. A cut on that path pays for the root
comparison. Consecutive levels also share a column endpoint, where either
the incident sectors form a fan or the two-vertex cut pays the second row.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.SourcePairs
open ConvexUnfolding.SectionG.SourcePatchDual
noncomputable section

theorem same_side_records (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (r a b : Nat) (hr : r<2) (hab : a<b) (hb : b≤srcN x) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    let f := fi (sideFace N r a)
    let g := fi (sideFace N r b)
    FwdB2.FanT (Labels.mesh x) M f g ∨ FwdB.CertAny Lay V (AdmW 4) f g (sideGap x) (rowGap x) := by
  intro N M fi f g
  have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  have ha : a<N := by omega
  have fa : sideFace N r a≤2*N := by unfold sideFace; split <;> omega
  have fb : sideFace N r b≤2*N := by unfold sideFace; split <;> omega
  apply source_axis_record x src e σ β hfwd Lay V hbound _ _ fa fb
  intro o s t ord U href hord hglu F hstrain
  let P := refP o
  obtain ⟨_,y,_,hp,hy,_⟩ := SourceFlat.reference_descends _ x src hfwd.1 o href a ha
  have walk := actual_root_walk x src e σ β hfwd o href U ord s t r a b hr (by omega) hb y hy hglu hord hstrain
  rcases walk with keep|jump
  · left
    exact retained_interval_fan x src hfwd.1 M route r a b hr (by omega) hb keep
  · rw [←hp] at jump
    obtain ⟨_,_,_,ht',_,ht,_,_⟩ := reference_source_data _ x src hfwd.1 o href
    rw [ht'] at ht
    have paid := Rat.le_trans (quarter_mass_paid (SectionB.FiniteSchedule.rowGapExponent (coeffHeight x)) (SectionB.FiniteSchedule.compressionBits (coeffHeight x)) N (srcT x) ht) jump
    by_cases adj : b=a+1
    · let c : Fin 4 := ⟨r,by omega⟩
      let d : Fin 4 := ⟨3-r,by omega⟩
      have hc : sectorFace N a c.val=sideFace N r a := by
        have rh : r=0 ∨ r=1 := by omega
        rcases rh with rfl|rfl <;> rfl
      have hd : sectorFace N a d.val=sideFace N r b := by
        rw [adj]
        have rh : r=0 ∨ r=1 := by omega
        rcases rh with rfl|rfl <;> rfl
      obtain ⟨ss,hlen,hN,hw⟩ := actual_forward_word x src e σ β hfwd
      have h := sector_cases ss β hlen N a hN ha c d
      change forwardArc _ c.val d.val=true ∨ forwardArc _ d.val c.val=true ∨ _ at h
      rw [←hw] at h
      rcases h with path|path|⟨z,rung,cut,hiso⟩
      · left
        have hfan := sector_fan x src hfwd.1 M route a ha c d (Or.inl path)
        change FwdB2.FanT (Labels.mesh x) M (fi (sectorFace N a c.val)) (fi (sectorFace N a d.val)) at hfan
        rw [hc,hd] at hfan
        exact hfan
      · left
        have hfan := sector_fan x src hfwd.1 M route a ha c d (Or.inr path)
        change FwdB2.FanT (Labels.mesh x) M (fi (sectorFace N a c.val)) (fi (sectorFace N a d.val)) at hfan
        rw [hc,hd] at hfan
        exact hfan
      · right
        have hz : z.val=r := by change r=z.val ∨ 3-r=z.val at hiso; omega
        rw [hz] at cut
        apply radial_axis x src hfwd.1 o href r a b hr hab hb F (rowGap x) paid
        intro eq
        rw [eq]
        exact actual_doublet x src e σ β hfwd o href U ord s t a r ha hr hglu hord hstrain cut rung
    · right
      exact radial_axis x src hfwd.1 o href r a b hr hab hb F (rowGap x) paid (fun he => False.elim (adj he))

#print axioms same_side_records
end
end ConvexUnfolding.SectionK.SourceSpokes
