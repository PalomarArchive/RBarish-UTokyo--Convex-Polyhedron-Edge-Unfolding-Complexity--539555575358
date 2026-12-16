module

public import ConvexUnfolding.Nets.Tables.ReliefLookupTrees2
public import ConvexUnfolding.Nets.Tables.ReliefLookupFlatCheck
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
public import ConvexUnfolding.Nets.Tables.ReliefContactGroups
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of `ReliefLookupTrees2` agree with their tables

Generated. A tree of an array literal is compared with `FastTable.ofList` of
its list in one kernel evaluation. A tree of the values of a function is compared value by value,
in pieces of 64, and `FastTable.tab_eq` turns the check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-- Entry `w` of the table behind `ipT`, read as the original lookup reads it. -/
def ipWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag incidencePositionData (w/128)).getD #[]) (w/16%8)).getD #[]) (w%16)).getD 0)

/-- Entry `w` of the table behind `wtT`, read as the original lookup reads it. -/
def wtWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag wordTagPages (w/256)).getD #[]) (w/16%16)).getD #[]) (w%16)).getD 0)

/-- Entry `w` of the table behind `ggT`, read as the original lookup reads it. -/
def ggWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag groupGuessData (w/128)).getD #[]) (w/16%8)).getD #[]) (w%16)).getD 0)

/-- Entry `w` of the table behind `entT`, read as the original lookup reads it. -/
def entWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag caseEntries (w/8)).getD #[]) (w%8)).getD 0)

set_option maxRecDepth 1000000 in
theorem repT_eq : repT = FastTable.ofList representativeAxes.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem potT_eq : potT = FastTable.ofList potentialCode.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem slT_eq : slT = FastTable.ofList slopeCode.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem arepT_eq : arepT = FastTable.ofList angleRepresentatives.toList := by decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ipT_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 ipT i = ipWord i))=true := by
  decide +kernel

theorem ipT_tab : (fun w => if w<1280 then FastTable.get 0 ipT w else ipWord w)=ipWord :=
  FastTable.tab_eq ipWord 1280 0 ipT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 ipT_c0 ipT_c1) ipT_c2) ipT_c3) ipT_c4) ipT_c5) ipT_c6) ipT_c7) ipT_c8) ipT_c9) ipT_c10) ipT_c11) ipT_c12) ipT_c13) ipT_c14) ipT_c15) ipT_c16) ipT_c17) ipT_c18) ipT_c19))

set_option maxRecDepth 100000 in
private theorem wtT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem wtT_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 wtT i = wtWord i))=true := by
  decide +kernel

theorem wtT_tab : (fun w => if w<1024 then FastTable.get 0 wtT w else wtWord w)=wtWord :=
  FastTable.tab_eq wtWord 1024 0 wtT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 wtT_c0 wtT_c1) wtT_c2) wtT_c3) wtT_c4) wtT_c5) wtT_c6) wtT_c7) wtT_c8) wtT_c9) wtT_c10) wtT_c11) wtT_c12) wtT_c13) wtT_c14) wtT_c15))

set_option maxRecDepth 100000 in
private theorem ggT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c20 : (List.range' 1280 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c21 : (List.range' 1344 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c22 : (List.range' 1408 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c23 : (List.range' 1472 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c24 : (List.range' 1536 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c25 : (List.range' 1600 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c26 : (List.range' 1664 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c27 : (List.range' 1728 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c28 : (List.range' 1792 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c29 : (List.range' 1856 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c30 : (List.range' 1920 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c31 : (List.range' 1984 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c32 : (List.range' 2048 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c33 : (List.range' 2112 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c34 : (List.range' 2176 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c35 : (List.range' 2240 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c36 : (List.range' 2304 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c37 : (List.range' 2368 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c38 : (List.range' 2432 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c39 : (List.range' 2496 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c40 : (List.range' 2560 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c41 : (List.range' 2624 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c42 : (List.range' 2688 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c43 : (List.range' 2752 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c44 : (List.range' 2816 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c45 : (List.range' 2880 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c46 : (List.range' 2944 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c47 : (List.range' 3008 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c48 : (List.range' 3072 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem ggT_c49 : (List.range' 3136 64).all
    (fun i => decide (FastTable.get 0 ggT i = ggWord i))=true := by
  decide +kernel

theorem ggT_tab : (fun w => if w<3200 then FastTable.get 0 ggT w else ggWord w)=ggWord :=
  FastTable.tab_eq ggWord 3200 0 ggT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 3136 64 (FastTable.join _ 0 3072 64 (FastTable.join _ 0 3008 64 (FastTable.join _ 0 2944 64 (FastTable.join _ 0 2880 64 (FastTable.join _ 0 2816 64 (FastTable.join _ 0 2752 64 (FastTable.join _ 0 2688 64 (FastTable.join _ 0 2624 64 (FastTable.join _ 0 2560 64 (FastTable.join _ 0 2496 64 (FastTable.join _ 0 2432 64 (FastTable.join _ 0 2368 64 (FastTable.join _ 0 2304 64 (FastTable.join _ 0 2240 64 (FastTable.join _ 0 2176 64 (FastTable.join _ 0 2112 64 (FastTable.join _ 0 2048 64 (FastTable.join _ 0 1984 64 (FastTable.join _ 0 1920 64 (FastTable.join _ 0 1856 64 (FastTable.join _ 0 1792 64 (FastTable.join _ 0 1728 64 (FastTable.join _ 0 1664 64 (FastTable.join _ 0 1600 64 (FastTable.join _ 0 1536 64 (FastTable.join _ 0 1472 64 (FastTable.join _ 0 1408 64 (FastTable.join _ 0 1344 64 (FastTable.join _ 0 1280 64 (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 ggT_c0 ggT_c1) ggT_c2) ggT_c3) ggT_c4) ggT_c5) ggT_c6) ggT_c7) ggT_c8) ggT_c9) ggT_c10) ggT_c11) ggT_c12) ggT_c13) ggT_c14) ggT_c15) ggT_c16) ggT_c17) ggT_c18) ggT_c19) ggT_c20) ggT_c21) ggT_c22) ggT_c23) ggT_c24) ggT_c25) ggT_c26) ggT_c27) ggT_c28) ggT_c29) ggT_c30) ggT_c31) ggT_c32) ggT_c33) ggT_c34) ggT_c35) ggT_c36) ggT_c37) ggT_c38) ggT_c39) ggT_c40) ggT_c41) ggT_c42) ggT_c43) ggT_c44) ggT_c45) ggT_c46) ggT_c47) ggT_c48) ggT_c49))

set_option maxRecDepth 100000 in
private theorem entT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem entT_c15 : (List.range' 960 48).all
    (fun i => decide (FastTable.get 0 entT i = entWord i))=true := by
  decide +kernel

theorem entT_tab : (fun w => if w<1008 then FastTable.get 0 entT w else entWord w)=entWord :=
  FastTable.tab_eq entWord 1008 0 entT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 960 48 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 entT_c0 entT_c1) entT_c2) entT_c3) entT_c4) entT_c5) entT_c6) entT_c7) entT_c8) entT_c9) entT_c10) entT_c11) entT_c12) entT_c13) entT_c14) entT_c15))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
