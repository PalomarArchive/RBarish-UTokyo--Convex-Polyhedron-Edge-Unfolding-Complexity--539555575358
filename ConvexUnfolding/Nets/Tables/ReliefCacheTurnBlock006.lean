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
theorem reliefcacheturn768 : (List.range' 768 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 768 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn776 : (List.range' 776 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 776 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn784 : (List.range' 784 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 784 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn792 : (List.range' 792 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 792 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn800 : (List.range' 800 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 800 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn808 : (List.range' 808 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 808 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn816 : (List.range' 816 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 816 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn824 : (List.range' 824 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 824 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn832 : (List.range' 832 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 832 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn840 : (List.range' 840 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 840 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn848 : (List.range' 848 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 848 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn856 : (List.range' 856 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 856 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn864 : (List.range' 864 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 864 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn872 : (List.range' 872 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 872 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn880 : (List.range' 880 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 880 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn888 : (List.range' 888 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 888 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn6 (a : Nat) (lo : 768≤a) (hi : a<896) : RecordCache.checkTurn a=true := by
  by_cases s832 : a<832
  ·
    by_cases s800 : a<800
    ·
      by_cases s784 : a<784
      ·
        by_cases s776 : a<776
        ·
          exact List.all_eq_true.mp reliefcacheturn768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn776 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s792 : a<792
        ·
          exact List.all_eq_true.mp reliefcacheturn784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn792 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s816 : a<816
      ·
        by_cases s808 : a<808
        ·
          exact List.all_eq_true.mp reliefcacheturn800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn808 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s824 : a<824
        ·
          exact List.all_eq_true.mp reliefcacheturn816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn824 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s864 : a<864
    ·
      by_cases s848 : a<848
      ·
        by_cases s840 : a<840
        ·
          exact List.all_eq_true.mp reliefcacheturn832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s856 : a<856
        ·
          exact List.all_eq_true.mp reliefcacheturn848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn856 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s880 : a<880
      ·
        by_cases s872 : a<872
        ·
          exact List.all_eq_true.mp reliefcacheturn864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn872 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s888 : a<888
        ·
          exact List.all_eq_true.mp reliefcacheturn880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn888 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
