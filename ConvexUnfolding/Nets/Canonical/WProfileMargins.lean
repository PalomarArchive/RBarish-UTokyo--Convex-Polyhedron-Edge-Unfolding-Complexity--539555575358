module

public import ConvexUnfolding.Nets.Canonical.WProfileB
public import ConvexUnfolding.Nets.Canonical.WActualRows
public import ConvexUnfolding.Nets.Canonical.WCoreAData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Positive margin of each packed or virtual row referenced by the W profiles
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem w_chunk_a : wChunkShape rpA 360 62=true := by decide +kernel

theorem w_profile_row_a (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<25585) :
    rowMargin (srcT x)/2<rowC fcA (fieldAt fcA stepsA (wSelectedHeight x o)) (wCoreRowA i) := by
  by_cases h : i<23102
  · obtain ⟨b,hb,hc⟩ := w_chunk_member rpA 360 62 i (by decide) w_chunk_a h
    simpa only [wCoreRowA,h,ite_true] using w_actual_pure_a H x src hx o hr b hb _ hc
  · have he : i-23102<nEtaA := by change i-23102<2483; omega
    have hm : etaRec (i-23102)∈etListA := List.mem_map.mpr ⟨_,List.mem_range.mpr he,rfl⟩
    simpa only [wCoreRowA,h,ite_false,etaRec] using w_actual_eta_a H x src hx o hr _ hm

theorem w_profile_virtual (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<3) :
    rowMargin (srcT x)/2<vrC (fieldAt fcA stepsA (wSelectedHeight x o)) (vRec i) :=
  w_actual_virtual_a H x src hx o hr _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩)


end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_row_a
#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_row_b
#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_virtual
