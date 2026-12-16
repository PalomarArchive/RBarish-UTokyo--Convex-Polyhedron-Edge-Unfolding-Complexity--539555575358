module
public import ConvexUnfolding.Nets.Tables.ReliefIndexedTables
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefindexwords200 : (List.range' 200 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords212 : (List.range' 212 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords224 : (List.range' 224 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords236 : (List.range' 236 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords248 : (List.range' 248 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords260 : (List.range' 260 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords272 : (List.range' 272 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords284 : (List.range' 284 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords296 : (List.range' 296 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords308 : (List.range' 308 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords320 : (List.range' 320 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords332 : (List.range' 332 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords344 : (List.range' 344 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords356 : (List.range' 356 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords368 : (List.range' 368 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords380 : (List.range' 380 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords392 : (List.range' 392 2).all indexWordsCheck=true := by decide +kernel
theorem checkRegionReliefIndexWords1 (a : Nat) (lo : 200≤a) (hi : a<394) : indexWordsCheck a=true := by
  by_cases s296 : a<296
  ·
    by_cases s248 : a<248
    ·
      by_cases s224 : a<224
      ·
        by_cases s212 : a<212
        ·
          exact List.all_eq_true.mp reliefindexwords200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords212 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s236 : a<236
        ·
          exact List.all_eq_true.mp reliefindexwords224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords236 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s272 : a<272
      ·
        by_cases s260 : a<260
        ·
          exact List.all_eq_true.mp reliefindexwords248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s284 : a<284
        ·
          exact List.all_eq_true.mp reliefindexwords272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords284 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s344 : a<344
    ·
      by_cases s320 : a<320
      ·
        by_cases s308 : a<308
        ·
          exact List.all_eq_true.mp reliefindexwords296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords308 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s332 : a<332
        ·
          exact List.all_eq_true.mp reliefindexwords320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords332 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s368 : a<368
      ·
        by_cases s356 : a<356
        ·
          exact List.all_eq_true.mp reliefindexwords344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords356 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s380 : a<380
        ·
          exact List.all_eq_true.mp reliefindexwords368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s392 : a<392
          ·
            exact List.all_eq_true.mp reliefindexwords380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefindexwords392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
