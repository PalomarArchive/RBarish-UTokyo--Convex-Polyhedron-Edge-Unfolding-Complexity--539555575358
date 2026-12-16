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
private theorem links768 : (List.range' 768 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links784 : (List.range' 784 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links800 : (List.range' 800 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links816 : (List.range' 816 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links832 : (List.range' 832 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links848 : (List.range' 848 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links864 : (List.range' 864 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links880 : (List.range' 880 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel

theorem checkedIntegerFaces6 (a : Nat) (lo : 768≤a) (hi : a<896) : RecordCache.integerFaceLink a=true := by
  have hs : (List.range' 768 128).all RecordCache.integerFaceLink=true :=
    (checked_append 768 64 64 (checked_append 768 32 32 (checked_append 768 16 16 links768 links784) (checked_append 800 16 16 links800 links816)) (checked_append 832 32 32 (checked_append 832 16 16 links832 links848) (checked_append 864 16 16 links864 links880)))
  exact List.all_eq_true.mp hs a (List.mem_range'_1.mpr ⟨lo,hi⟩)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
