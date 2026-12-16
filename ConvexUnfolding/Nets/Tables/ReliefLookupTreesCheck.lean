module

public import ConvexUnfolding.Nets.Tables.ReliefLookupFlatCheck
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefCoverageNeighbor

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal word trees agree with their tables

Generated. The flat tables are checked in `ReliefLookupFlatCheck`. A paged table is compared word by word, in pieces of 64 words, with the word
read through its pages exactly as the original lookup reads it; `FastTable.tab_eq` turns the
check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

set_option maxRecDepth 1000000 in
theorem f0T_eq : f0T = FastTable.ofList extFaces0 := by decide +kernel

/-- Word `w` of `groupAddressData`, read through the pages as the original lookup does. -/
def gaWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag groupAddressData (w/128)).getD #[]) (w/16%8)).getD #[]) (w%16)).getD 0)

set_option maxRecDepth 100000 in
private theorem gaT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem gaT_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 gaT i = gaWord i))=true := by
  decide +kernel

theorem gaT_tab : (fun w => if w<1280 then FastTable.get 0 gaT w else gaWord w)=gaWord :=
  FastTable.tab_eq gaWord 1280 0 gaT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 gaT_c0 gaT_c1) gaT_c2) gaT_c3) gaT_c4) gaT_c5) gaT_c6) gaT_c7) gaT_c8) gaT_c9) gaT_c10) gaT_c11) gaT_c12) gaT_c13) gaT_c14) gaT_c15) gaT_c16) gaT_c17) gaT_c18) gaT_c19))

/-- Word `w` of `groupInfoData`, read through the pages as the original lookup does. -/
def giWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag groupInfoData (w/128)).getD #[]) (w/16%8)).getD #[]) (w%16)).getD 0)

set_option maxRecDepth 100000 in
private theorem giT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 giT i = giWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem giT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 giT i = giWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem giT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 giT i = giWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem giT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 giT i = giWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem giT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 giT i = giWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem giT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 giT i = giWord i))=true := by
  decide +kernel

theorem giT_tab : (fun w => if w<384 then FastTable.get 0 giT w else giWord w)=giWord :=
  FastTable.tab_eq giWord 384 0 giT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 giT_c0 giT_c1) giT_c2) giT_c3) giT_c4) giT_c5))

/-- Word `w` of `faceStampPages`, read through the pages as the original lookup does. -/
def fsWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag faceStampPages (w/256)).getD #[]) (w/16%16)).getD #[]) (w%16)).getD 0)

set_option maxRecDepth 100000 in
private theorem fsT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem fsT_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 fsT i = fsWord i))=true := by
  decide +kernel

theorem fsT_tab : (fun w => if w<1280 then FastTable.get 0 fsT w else fsWord w)=fsWord :=
  FastTable.tab_eq fsWord 1280 0 fsT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 fsT_c0 fsT_c1) fsT_c2) fsT_c3) fsT_c4) fsT_c5) fsT_c6) fsT_c7) fsT_c8) fsT_c9) fsT_c10) fsT_c11) fsT_c12) fsT_c13) fsT_c14) fsT_c15) fsT_c16) fsT_c17) fsT_c18) fsT_c19))

/-- Word `w` of `ExteriorAtlas.ranks`. -/
def rkWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ConvexUnfolding.SectionK.ExteriorAtlas.ranks (w/16)).getD #[]) (w%16)).getD 0)

set_option maxRecDepth 100000 in
private theorem rkT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rkT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rkT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rkT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rkT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rkT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem rkT_c6 : (List.range' 384 16).all
    (fun i => decide (FastTable.get 0 rkT i = rkWord i))=true := by
  decide +kernel

theorem rkT_tab : (fun w => if w<400 then FastTable.get 0 rkT w else rkWord w)=rkWord :=
  FastTable.tab_eq rkWord 400 0 rkT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 384 16 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 rkT_c0 rkT_c1) rkT_c2) rkT_c3) rkT_c4) rkT_c5) rkT_c6))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
