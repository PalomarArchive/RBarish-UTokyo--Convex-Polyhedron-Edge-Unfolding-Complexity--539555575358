module

public import ConvexUnfolding.Nets.Tables.ReliefLookupDeltas
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of `ReliefLookupDeltas` agree with their tables

Generated. A tree of an array literal is compared with `FastTable.ofList` of
its list in one kernel evaluation. A tree of the values of a function is compared value by value,
in pieces of 64, and `FastTable.tab_eq` turns the check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-- Entry `w` of the table behind `dgT`, read as the original lookup reads it. -/
def dgVal (w : Nat) : Int × Int :=
  cachedDelta w

set_option maxRecDepth 100000 in
private theorem dgT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c20 : (List.range' 1280 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c21 : (List.range' 1344 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c22 : (List.range' 1408 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c23 : (List.range' 1472 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c24 : (List.range' 1536 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c25 : (List.range' 1600 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c26 : (List.range' 1664 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c27 : (List.range' 1728 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c28 : (List.range' 1792 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c29 : (List.range' 1856 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c30 : (List.range' 1920 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c31 : (List.range' 1984 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c32 : (List.range' 2048 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c33 : (List.range' 2112 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c34 : (List.range' 2176 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c35 : (List.range' 2240 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c36 : (List.range' 2304 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c37 : (List.range' 2368 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c38 : (List.range' 2432 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c39 : (List.range' 2496 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c40 : (List.range' 2560 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c41 : (List.range' 2624 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c42 : (List.range' 2688 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c43 : (List.range' 2752 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c44 : (List.range' 2816 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c45 : (List.range' 2880 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c46 : (List.range' 2944 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c47 : (List.range' 3008 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c48 : (List.range' 3072 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c49 : (List.range' 3136 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c50 : (List.range' 3200 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c51 : (List.range' 3264 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c52 : (List.range' 3328 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c53 : (List.range' 3392 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c54 : (List.range' 3456 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c55 : (List.range' 3520 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c56 : (List.range' 3584 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c57 : (List.range' 3648 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c58 : (List.range' 3712 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c59 : (List.range' 3776 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c60 : (List.range' 3840 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c61 : (List.range' 3904 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c62 : (List.range' 3968 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c63 : (List.range' 4032 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c64 : (List.range' 4096 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c65 : (List.range' 4160 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c66 : (List.range' 4224 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c67 : (List.range' 4288 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c68 : (List.range' 4352 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c69 : (List.range' 4416 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c70 : (List.range' 4480 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c71 : (List.range' 4544 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c72 : (List.range' 4608 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c73 : (List.range' 4672 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c74 : (List.range' 4736 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c75 : (List.range' 4800 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c76 : (List.range' 4864 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c77 : (List.range' 4928 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c78 : (List.range' 4992 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c79 : (List.range' 5056 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c80 : (List.range' 5120 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c81 : (List.range' 5184 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c82 : (List.range' 5248 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c83 : (List.range' 5312 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c84 : (List.range' 5376 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem dgT_c85 : (List.range' 5440 64).all
    (fun i => decide (FastTable.get (0,0) dgT i = dgVal i))=true := by
  decide +kernel

theorem dgT_tab : (fun w => if w<5504 then FastTable.get (0,0) dgT w else dgVal w)=dgVal :=
  FastTable.tab_eq dgVal 5504 (0,0) dgT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 5440 64 (FastTable.join _ 0 5376 64 (FastTable.join _ 0 5312 64 (FastTable.join _ 0 5248 64 (FastTable.join _ 0 5184 64 (FastTable.join _ 0 5120 64 (FastTable.join _ 0 5056 64 (FastTable.join _ 0 4992 64 (FastTable.join _ 0 4928 64 (FastTable.join _ 0 4864 64 (FastTable.join _ 0 4800 64 (FastTable.join _ 0 4736 64 (FastTable.join _ 0 4672 64 (FastTable.join _ 0 4608 64 (FastTable.join _ 0 4544 64 (FastTable.join _ 0 4480 64 (FastTable.join _ 0 4416 64 (FastTable.join _ 0 4352 64 (FastTable.join _ 0 4288 64 (FastTable.join _ 0 4224 64 (FastTable.join _ 0 4160 64 (FastTable.join _ 0 4096 64 (FastTable.join _ 0 4032 64 (FastTable.join _ 0 3968 64 (FastTable.join _ 0 3904 64 (FastTable.join _ 0 3840 64 (FastTable.join _ 0 3776 64 (FastTable.join _ 0 3712 64 (FastTable.join _ 0 3648 64 (FastTable.join _ 0 3584 64 (FastTable.join _ 0 3520 64 (FastTable.join _ 0 3456 64 (FastTable.join _ 0 3392 64 (FastTable.join _ 0 3328 64 (FastTable.join _ 0 3264 64 (FastTable.join _ 0 3200 64 (FastTable.join _ 0 3136 64 (FastTable.join _ 0 3072 64 (FastTable.join _ 0 3008 64 (FastTable.join _ 0 2944 64 (FastTable.join _ 0 2880 64 (FastTable.join _ 0 2816 64 (FastTable.join _ 0 2752 64 (FastTable.join _ 0 2688 64 (FastTable.join _ 0 2624 64 (FastTable.join _ 0 2560 64 (FastTable.join _ 0 2496 64 (FastTable.join _ 0 2432 64 (FastTable.join _ 0 2368 64 (FastTable.join _ 0 2304 64 (FastTable.join _ 0 2240 64 (FastTable.join _ 0 2176 64 (FastTable.join _ 0 2112 64 (FastTable.join _ 0 2048 64 (FastTable.join _ 0 1984 64 (FastTable.join _ 0 1920 64 (FastTable.join _ 0 1856 64 (FastTable.join _ 0 1792 64 (FastTable.join _ 0 1728 64 (FastTable.join _ 0 1664 64 (FastTable.join _ 0 1600 64 (FastTable.join _ 0 1536 64 (FastTable.join _ 0 1472 64 (FastTable.join _ 0 1408 64 (FastTable.join _ 0 1344 64 (FastTable.join _ 0 1280 64 (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 dgT_c0 dgT_c1) dgT_c2) dgT_c3) dgT_c4) dgT_c5) dgT_c6) dgT_c7) dgT_c8) dgT_c9) dgT_c10) dgT_c11) dgT_c12) dgT_c13) dgT_c14) dgT_c15) dgT_c16) dgT_c17) dgT_c18) dgT_c19) dgT_c20) dgT_c21) dgT_c22) dgT_c23) dgT_c24) dgT_c25) dgT_c26) dgT_c27) dgT_c28) dgT_c29) dgT_c30) dgT_c31) dgT_c32) dgT_c33) dgT_c34) dgT_c35) dgT_c36) dgT_c37) dgT_c38) dgT_c39) dgT_c40) dgT_c41) dgT_c42) dgT_c43) dgT_c44) dgT_c45) dgT_c46) dgT_c47) dgT_c48) dgT_c49) dgT_c50) dgT_c51) dgT_c52) dgT_c53) dgT_c54) dgT_c55) dgT_c56) dgT_c57) dgT_c58) dgT_c59) dgT_c60) dgT_c61) dgT_c62) dgT_c63) dgT_c64) dgT_c65) dgT_c66) dgT_c67) dgT_c68) dgT_c69) dgT_c70) dgT_c71) dgT_c72) dgT_c73) dgT_c74) dgT_c75) dgT_c76) dgT_c77) dgT_c78) dgT_c79) dgT_c80) dgT_c81) dgT_c82) dgT_c83) dgT_c84) dgT_c85))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
