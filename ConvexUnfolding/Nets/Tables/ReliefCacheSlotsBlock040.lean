module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefSlotTags
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem masked20480 : (List.range' 20480 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20512 : (List.range' 20512 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20544 : (List.range' 20544 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20576 : (List.range' 20576 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20608 : (List.range' 20608 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20640 : (List.range' 20640 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20672 : (List.range' 20672 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20704 : (List.range' 20704 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20736 : (List.range' 20736 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20768 : (List.range' 20768 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20800 : (List.range' 20800 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20832 : (List.range' 20832 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20864 : (List.range' 20864 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20896 : (List.range' 20896 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20928 : (List.range' 20928 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked20960 : (List.range' 20960 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel

theorem checkRegionReliefCacheSlots40 (a : Nat) (lo : 20480≤a) (hi : a<20992) : RecordCache.checkSlots a=true := by
  have full : (List.range' 20480 512).all RecordCache.recordTagMatches=true :=
    (checked_append 20480 256 256
      (checked_append 20480 128 128
      (checked_append 20480 64 64
      (checked_append 20480 32 32
      masked20480
      masked20512)
      (checked_append 20544 32 32
      masked20544
      masked20576))
      (checked_append 20608 64 64
      (checked_append 20608 32 32
      masked20608
      masked20640)
      (checked_append 20672 32 32
      masked20672
      masked20704)))
      (checked_append 20736 128 128
      (checked_append 20736 64 64
      (checked_append 20736 32 32
      masked20736
      masked20768)
      (checked_append 20800 32 32
      masked20800
      masked20832))
      (checked_append 20864 64 64
      (checked_append 20864 32 32
      masked20864
      masked20896)
      (checked_append 20928 32 32
      masked20928
      masked20960))))
  exact RecordCache.slots_of_tag a (List.all_eq_true.mp full a (List.mem_range'_1.mpr ⟨lo,hi⟩)) RecordCache.face_tags

end ConvexUnfolding.SectionK.ReliefPackets.Winding
