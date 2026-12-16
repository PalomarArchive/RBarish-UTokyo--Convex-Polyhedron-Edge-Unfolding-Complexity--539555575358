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
private theorem links1152 : (List.range' 1152 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1168 : (List.range' 1168 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1184 : (List.range' 1184 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1200 : (List.range' 1200 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1216 : (List.range' 1216 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1232 : (List.range' 1232 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1248 : (List.range' 1248 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1264 : (List.range' 1264 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel

theorem checkedIntegerFaces9 (a : Nat) (lo : 1152≤a) (hi : a<1280) : RecordCache.integerFaceLink a=true := by
  have hs : (List.range' 1152 128).all RecordCache.integerFaceLink=true :=
    (checked_append 1152 64 64 (checked_append 1152 32 32 (checked_append 1152 16 16 links1152 links1168) (checked_append 1184 16 16 links1184 links1200)) (checked_append 1216 32 32 (checked_append 1216 16 16 links1216 links1232) (checked_append 1248 16 16 links1248 links1264)))
  exact List.all_eq_true.mp hs a (List.mem_range'_1.mpr ⟨lo,hi⟩)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
