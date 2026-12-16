module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
public import ConvexUnfolding.Nets.Tables.ReliefFaceLinkInt
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem links896 : (List.range' 896 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links912 : (List.range' 912 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links928 : (List.range' 928 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links944 : (List.range' 944 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links960 : (List.range' 960 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links976 : (List.range' 976 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links992 : (List.range' 992 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1008 : (List.range' 1008 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel

theorem checkedIntegerFaces7 (a : Nat) (lo : 896≤a) (hi : a<1024) : RecordCache.integerFaceLink a=true := by
  have hs : (List.range' 896 128).all RecordCache.integerFaceLink=true :=
    (checked_append 896 64 64 (checked_append 896 32 32 (checked_append 896 16 16 links896 links912) (checked_append 928 16 16 links928 links944)) (checked_append 960 32 32 (checked_append 960 16 16 links960 links976) (checked_append 992 16 16 links992 links1008)))
  exact List.all_eq_true.mp hs a (List.mem_range'_1.mpr ⟨lo,hi⟩)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
