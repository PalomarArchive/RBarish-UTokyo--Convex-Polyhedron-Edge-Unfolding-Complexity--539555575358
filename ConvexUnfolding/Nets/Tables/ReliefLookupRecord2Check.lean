module

public import ConvexUnfolding.Nets.Tables.ReliefLookupRecord2
public import ConvexUnfolding.Nets.Tables.ReliefSlotTagTable
public import ConvexUnfolding.Nets.Tables.ReliefFaceLinkInt

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of `ReliefLookupRecord2` agree with their tables

Generated. A tree of an array literal is compared with `FastTable.ofList` of
its list in one kernel evaluation. A tree of the values of a function is compared value by value,
in pieces of 64, and `FastTable.tab_eq` turns the check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-- Entry `w` of the table behind `faceTagW`, read as the original lookup reads it. -/
def faceTagWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag RecordCache.faceTagPages (w/16)).getD #[]) (w%16)).getD 0)

set_option maxRecDepth 100000 in
private theorem faceTagW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 faceTagW i = faceTagWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceTagW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 faceTagW i = faceTagWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceTagW_c2 : (List.range' 128 48).all
    (fun i => decide (FastTable.get 0 faceTagW i = faceTagWord i))=true := by
  decide +kernel

theorem faceTagW_tab : (fun w => if w<176 then FastTable.get 0 faceTagW w else faceTagWord w)=faceTagWord :=
  FastTable.tab_eq faceTagWord 176 0 faceTagW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 128 48 (FastTable.join _ 0 64 64 faceTagW_c0 faceTagW_c1) faceTagW_c2))

set_option maxRecDepth 1000000 in
theorem faceClassT_eq : faceClassT = FastTable.ofList RecordCache.faceClassWords.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem faceRepT_eq : faceRepT = FastTable.ofList RecordCache.faceRepWords.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem validMaskT_eq : validMaskT = FastTable.ofList RecordCache.validTurnMasks.toList := by decide +kernel

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
