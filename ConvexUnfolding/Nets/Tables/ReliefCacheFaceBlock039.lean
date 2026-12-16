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
private theorem links4992 : (List.range' 4992 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5008 : (List.range' 5008 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5024 : (List.range' 5024 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5040 : (List.range' 5040 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5056 : (List.range' 5056 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5072 : (List.range' 5072 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5088 : (List.range' 5088 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links5104 : (List.range' 5104 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel

theorem checkedIntegerFaces39 (a : Nat) (lo : 4992≤a) (hi : a<5120) : RecordCache.integerFaceLink a=true := by
  have hs : (List.range' 4992 128).all RecordCache.integerFaceLink=true :=
    (checked_append 4992 64 64 (checked_append 4992 32 32 (checked_append 4992 16 16 links4992 links5008) (checked_append 5024 16 16 links5024 links5040)) (checked_append 5056 32 32 (checked_append 5056 16 16 links5056 links5072) (checked_append 5088 16 16 links5088 links5104)))
  exact List.all_eq_true.mp hs a (List.mem_range'_1.mpr ⟨lo,hi⟩)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
