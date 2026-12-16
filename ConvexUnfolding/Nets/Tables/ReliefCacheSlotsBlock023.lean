module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefSlotTags
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem masked11776 : (List.range' 11776 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked11808 : (List.range' 11808 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked11840 : (List.range' 11840 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked11872 : (List.range' 11872 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked11904 : (List.range' 11904 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked11936 : (List.range' 11936 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked11968 : (List.range' 11968 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12000 : (List.range' 12000 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12032 : (List.range' 12032 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12064 : (List.range' 12064 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12096 : (List.range' 12096 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12128 : (List.range' 12128 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12160 : (List.range' 12160 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12192 : (List.range' 12192 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12224 : (List.range' 12224 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked12256 : (List.range' 12256 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel

theorem checkRegionReliefCacheSlots23 (a : Nat) (lo : 11776≤a) (hi : a<12288) : RecordCache.checkSlots a=true := by
  have full : (List.range' 11776 512).all RecordCache.recordTagMatches=true :=
    (checked_append 11776 256 256
      (checked_append 11776 128 128
      (checked_append 11776 64 64
      (checked_append 11776 32 32
      masked11776
      masked11808)
      (checked_append 11840 32 32
      masked11840
      masked11872))
      (checked_append 11904 64 64
      (checked_append 11904 32 32
      masked11904
      masked11936)
      (checked_append 11968 32 32
      masked11968
      masked12000)))
      (checked_append 12032 128 128
      (checked_append 12032 64 64
      (checked_append 12032 32 32
      masked12032
      masked12064)
      (checked_append 12096 32 32
      masked12096
      masked12128))
      (checked_append 12160 64 64
      (checked_append 12160 32 32
      masked12160
      masked12192)
      (checked_append 12224 32 32
      masked12224
      masked12256))))
  exact RecordCache.slots_of_tag a (List.all_eq_true.mp full a (List.mem_range'_1.mpr ⟨lo,hi⟩)) RecordCache.face_tags

end ConvexUnfolding.SectionK.ReliefPackets.Winding
