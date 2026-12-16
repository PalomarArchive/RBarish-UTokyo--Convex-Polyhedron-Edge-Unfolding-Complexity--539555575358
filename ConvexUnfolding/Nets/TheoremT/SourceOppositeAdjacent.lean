module
public import ConvexUnfolding.Nets.TheoremT.SourceOppositeAxis
public import ConvexUnfolding.Nets.TheoremT.SourceSameSide
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The shared column endpoint of two opposite source sectors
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

theorem opposite_adjacent (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (r i : Nat) (hr : r<2) (hi : i+1<srcN x) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    let f := fi (sideFace N r i)
    let g := fi (sideFace N (1-r) (i+1))
    FwdB2.FanT (Labels.mesh x) M f g ∨ FwdB.CertAny Lay V (AdmW 4) f g (sideGap x) (rowGap x) := by
  intro N M fi f g
  change i+1<N at hi
  have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  let c : Fin 4 := ⟨r,by omega⟩
  let d : Fin 4 := ⟨2+r,by omega⟩
  have hc : sectorFace N i c.val=sideFace N r i := by
    have rh : r=0 ∨ r=1 := by omega
    rcases rh with rfl|rfl <;> rfl
  have hd : sectorFace N i d.val=sideFace N (1-r) (i+1) := by
    have rh : r=0 ∨ r=1 := by omega
    rcases rh with rfl|rfl <;> rfl
  obtain ⟨ss,hlen,hN,hw⟩ := actual_forward_word x src e σ β hfwd
  have h := sector_cases ss β hlen N i hN (by omega) c d
  change forwardArc _ c.val d.val=true ∨ forwardArc _ d.val c.val=true ∨ _ at h
  rw [←hw] at h
  rcases h with path|path|⟨z,rung,cut,hiso⟩
  · left
    have hfan := sector_fan x src hfwd.1 M route i (by omega) c d (Or.inl path)
    change FwdB2.FanT (Labels.mesh x) M (fi (sectorFace N i c.val)) (fi (sectorFace N i d.val)) at hfan
    rw [hc,hd] at hfan
    exact hfan
  · left
    have hfan := sector_fan x src hfwd.1 M route i (by omega) c d (Or.inr path)
    change FwdB2.FanT (Labels.mesh x) M (fi (sectorFace N i c.val)) (fi (sectorFace N i d.val)) at hfan
    rw [hc,hd] at hfan
    exact hfan
  · have hz : z.val=r := by change r=z.val ∨ 2+r=z.val at hiso; omega
    rw [hz] at cut
    have next := (packet_bits ss β hlen i r (by omega) hr (hw ▸ cut)).2.1 (by omega)
    rw [←hw] at next
    have ha : sideFace N r i≤2*N := by dsimp [sideFace]; split <;> omega
    have hb : sideFace N (1-r) (i+1)≤2*N := by dsimp [sideFace]; split <;> omega
    apply source_axis_record x src e σ β hfwd Lay V hbound _ _ ha hb
    intro o s t ord U href hord hglu F hstrain
    right
    apply opposed_axis x src hfwd.1 o href r i hr hi F _
    let rest : Nat → Nat → Nat := fun _ _ => 0
    have hw : 285+i+1∈DS.nbS N (285+i) := by rw [BE.nbS_int N i hi]; simp
    have he := (source_star_field_glue x src hfwd.1 M route U hglu ord hord s t rest i (by omega) _ hw
        (BE.rung_ok' N M i hi next)).1
    rw [DS.sf7 N rest i hi,DS.sf8 N rest i hi] at he
    have actual := actual_doublet x src e σ β hfwd o href U ord s t i r (by omega) hr hglu hord hstrain cut rung
    have eq : sourceU N F (sideFace N (1-r) (i+1)) (285+i)=sourceU N F (sideFace N r (i+1)) (285+i) := by
      have rh : r=0 ∨ r=1 := by omega
      rcases rh with rfl|rfl <;> simp only [sideFace,hi,ite_true,Nat.add_zero,Nat.sub_zero,Nat.sub_self]
      · exact he
      · exact he.symm
    rw [eq]
    exact actual

#print axioms opposite_adjacent
end
end ConvexUnfolding.SectionK.SourceSpokes
