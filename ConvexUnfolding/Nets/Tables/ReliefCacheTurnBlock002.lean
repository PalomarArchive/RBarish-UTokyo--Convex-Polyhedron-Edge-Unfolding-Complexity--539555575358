module
public import ConvexUnfolding.Nets.Tables.ReliefLookupStored
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalStored
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheturn256 : (List.range' 256 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 256 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn264 : (List.range' 264 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 264 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn272 : (List.range' 272 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 272 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn280 : (List.range' 280 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 280 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn288 : (List.range' 288 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 288 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn296 : (List.range' 296 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 296 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn304 : (List.range' 304 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 304 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn312 : (List.range' 312 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 312 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn320 : (List.range' 320 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 320 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn328 : (List.range' 328 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 328 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn336 : (List.range' 336 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 336 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn344 : (List.range' 344 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 344 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn352 : (List.range' 352 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 352 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn360 : (List.range' 360 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 360 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn368 : (List.range' 368 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 368 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn376 : (List.range' 376 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 376 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn2 (a : Nat) (lo : 256≤a) (hi : a<384) : RecordCache.checkTurn a=true := by
  by_cases s320 : a<320
  ·
    by_cases s288 : a<288
    ·
      by_cases s272 : a<272
      ·
        by_cases s264 : a<264
        ·
          exact List.all_eq_true.mp reliefcacheturn256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s280 : a<280
        ·
          exact List.all_eq_true.mp reliefcacheturn272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s304 : a<304
      ·
        by_cases s296 : a<296
        ·
          exact List.all_eq_true.mp reliefcacheturn288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s312 : a<312
        ·
          exact List.all_eq_true.mp reliefcacheturn304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s352 : a<352
    ·
      by_cases s336 : a<336
      ·
        by_cases s328 : a<328
        ·
          exact List.all_eq_true.mp reliefcacheturn320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s344 : a<344
        ·
          exact List.all_eq_true.mp reliefcacheturn336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s368 : a<368
      ·
        by_cases s360 : a<360
        ·
          exact List.all_eq_true.mp reliefcacheturn352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s376 : a<376
        ·
          exact List.all_eq_true.mp reliefcacheturn368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
