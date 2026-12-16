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
theorem reliefcacheturn896 : (List.range' 896 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 896 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn904 : (List.range' 904 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 904 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn912 : (List.range' 912 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 912 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn920 : (List.range' 920 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 920 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn928 : (List.range' 928 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 928 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn936 : (List.range' 936 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 936 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn944 : (List.range' 944 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 944 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn952 : (List.range' 952 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 952 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn960 : (List.range' 960 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 960 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn968 : (List.range' 968 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 968 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn976 : (List.range' 976 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 976 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn984 : (List.range' 984 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 984 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn992 : (List.range' 992 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 992 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1000 : (List.range' 1000 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1000 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1008 : (List.range' 1008 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1008 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1016 : (List.range' 1016 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1016 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn7 (a : Nat) (lo : 896≤a) (hi : a<1024) : RecordCache.checkTurn a=true := by
  by_cases s960 : a<960
  ·
    by_cases s928 : a<928
    ·
      by_cases s912 : a<912
      ·
        by_cases s904 : a<904
        ·
          exact List.all_eq_true.mp reliefcacheturn896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn904 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s920 : a<920
        ·
          exact List.all_eq_true.mp reliefcacheturn912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s944 : a<944
      ·
        by_cases s936 : a<936
        ·
          exact List.all_eq_true.mp reliefcacheturn928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn936 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s952 : a<952
        ·
          exact List.all_eq_true.mp reliefcacheturn944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn952 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s992 : a<992
    ·
      by_cases s976 : a<976
      ·
        by_cases s968 : a<968
        ·
          exact List.all_eq_true.mp reliefcacheturn960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn968 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s984 : a<984
        ·
          exact List.all_eq_true.mp reliefcacheturn976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn984 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1008 : a<1008
      ·
        by_cases s1000 : a<1000
        ·
          exact List.all_eq_true.mp reliefcacheturn992 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1016 : a<1016
        ·
          exact List.all_eq_true.mp reliefcacheturn1008 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1016 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
