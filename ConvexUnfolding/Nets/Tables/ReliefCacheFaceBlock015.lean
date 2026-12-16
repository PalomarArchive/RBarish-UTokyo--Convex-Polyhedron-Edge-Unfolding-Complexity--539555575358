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
private theorem links1920 : (List.range' 1920 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1936 : (List.range' 1936 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1952 : (List.range' 1952 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1968 : (List.range' 1968 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links1984 : (List.range' 1984 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links2000 : (List.range' 2000 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links2016 : (List.range' 2016 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem links2032 : (List.range' 2032 16).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel

theorem checkedIntegerFaces15 (a : Nat) (lo : 1920≤a) (hi : a<2048) : RecordCache.integerFaceLink a=true := by
  have hs : (List.range' 1920 128).all RecordCache.integerFaceLink=true :=
    (checked_append 1920 64 64 (checked_append 1920 32 32 (checked_append 1920 16 16 links1920 links1936) (checked_append 1952 16 16 links1952 links1968)) (checked_append 1984 32 32 (checked_append 1984 16 16 links1984 links2000) (checked_append 2016 16 16 links2016 links2032)))
  exact List.all_eq_true.mp hs a (List.mem_range'_1.mpr ⟨lo,hi⟩)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
