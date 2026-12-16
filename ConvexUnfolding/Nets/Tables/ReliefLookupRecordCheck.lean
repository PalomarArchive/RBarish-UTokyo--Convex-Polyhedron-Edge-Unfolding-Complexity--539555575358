module

public import ConvexUnfolding.Nets.Tables.ReliefLookupRecord
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of `ReliefLookupRecord` agree with their tables

Generated. A tree of an array literal is compared with `FastTable.ofList` of
its list in one kernel evaluation. A tree of the values of a function is compared value by value,
in pieces of 64, and `FastTable.tab_eq` turns the check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-- Entry `w` of the table behind `coordCodeW`, read as the original lookup reads it. -/
def coordCodeWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.coordCodeT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `faceCornerW`, read as the original lookup reads it. -/
def faceCornerWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.faceCornerT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `faceRootW`, read as the original lookup reads it. -/
def faceRootWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.faceRootT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `facePointW`, read as the original lookup reads it. -/
def facePointWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.facePointT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `faceVectorW`, read as the original lookup reads it. -/
def faceVectorWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.faceVectorT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `pointRepW`, read as the original lookup reads it. -/
def pointRepWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.pointRepT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `turnPointW`, read as the original lookup reads it. -/
def turnPointWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.turnPointT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `turnIdW`, read as the original lookup reads it. -/
def turnIdWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.turnIdT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `turnVectorW`, read as the original lookup reads it. -/
def turnVectorWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.turnVectorT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `turnSlotW`, read as the original lookup reads it. -/
def turnSlotWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.turnSlotT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `angleCornerW`, read as the original lookup reads it. -/
def angleCornerWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.angleCornerT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `angleIdW`, read as the original lookup reads it. -/
def angleIdWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.angleIdT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `slotAW`, read as the original lookup reads it. -/
def slotAWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.slotAT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `slotBW`, read as the original lookup reads it. -/
def slotBWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.slotBT (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `slotEW`, read as the original lookup reads it. -/
def slotEWord (w : Nat) : Nat :=
  ((FastTable.ag ((FastTable.ag ((FastTable.ag RecordCache.slotET (w/1024)).getD #[]) (w/32%32)).getD #[]) (w%32)).getD 0)

/-- Entry `w` of the table behind `angleDenV`, read as the original lookup reads it. -/
def angleDenVal (w : Nat) : Nat :=
  RecordCache.angleDen w

/-- Entry `w` of the table behind `angleXV`, read as the original lookup reads it. -/
def angleXVal (w : Nat) : Int :=
  RecordCache.angleX w

/-- Entry `w` of the table behind `angleYV`, read as the original lookup reads it. -/
def angleYVal (w : Nat) : Int :=
  RecordCache.angleY w

set_option maxRecDepth 100000 in
private theorem coordCodeW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 coordCodeW i = coordCodeWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem coordCodeW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 coordCodeW i = coordCodeWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem coordCodeW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 coordCodeW i = coordCodeWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem coordCodeW_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 coordCodeW i = coordCodeWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem coordCodeW_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 coordCodeW i = coordCodeWord i))=true := by
  decide +kernel

theorem coordCodeW_tab : (fun w => if w<320 then FastTable.get 0 coordCodeW w else coordCodeWord w)=coordCodeWord :=
  FastTable.tab_eq coordCodeWord 320 0 coordCodeW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 coordCodeW_c0 coordCodeW_c1) coordCodeW_c2) coordCodeW_c3) coordCodeW_c4))

set_option maxRecDepth 100000 in
private theorem faceCornerW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 faceCornerW i = faceCornerWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceCornerW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 faceCornerW i = faceCornerWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceCornerW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 faceCornerW i = faceCornerWord i))=true := by
  decide +kernel

theorem faceCornerW_tab : (fun w => if w<192 then FastTable.get 0 faceCornerW w else faceCornerWord w)=faceCornerWord :=
  FastTable.tab_eq faceCornerWord 192 0 faceCornerW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 faceCornerW_c0 faceCornerW_c1) faceCornerW_c2))

set_option maxRecDepth 100000 in
private theorem faceRootW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 faceRootW i = faceRootWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceRootW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 faceRootW i = faceRootWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceRootW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 faceRootW i = faceRootWord i))=true := by
  decide +kernel

theorem faceRootW_tab : (fun w => if w<192 then FastTable.get 0 faceRootW w else faceRootWord w)=faceRootWord :=
  FastTable.tab_eq faceRootWord 192 0 faceRootW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 faceRootW_c0 faceRootW_c1) faceRootW_c2))

set_option maxRecDepth 100000 in
private theorem facePointW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 facePointW i = facePointWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem facePointW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 facePointW i = facePointWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem facePointW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 facePointW i = facePointWord i))=true := by
  decide +kernel

theorem facePointW_tab : (fun w => if w<192 then FastTable.get 0 facePointW w else facePointWord w)=facePointWord :=
  FastTable.tab_eq facePointWord 192 0 facePointW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 facePointW_c0 facePointW_c1) facePointW_c2))

set_option maxRecDepth 100000 in
private theorem faceVectorW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 faceVectorW i = faceVectorWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceVectorW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 faceVectorW i = faceVectorWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem faceVectorW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 faceVectorW i = faceVectorWord i))=true := by
  decide +kernel

theorem faceVectorW_tab : (fun w => if w<192 then FastTable.get 0 faceVectorW w else faceVectorWord w)=faceVectorWord :=
  FastTable.tab_eq faceVectorWord 192 0 faceVectorW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 faceVectorW_c0 faceVectorW_c1) faceVectorW_c2))

set_option maxRecDepth 100000 in
private theorem pointRepW_c0 : (List.range' 0 32).all
    (fun i => decide (FastTable.get 0 pointRepW i = pointRepWord i))=true := by
  decide +kernel

theorem pointRepW_tab : (fun w => if w<32 then FastTable.get 0 pointRepW w else pointRepWord w)=pointRepWord :=
  FastTable.tab_eq pointRepWord 32 0 pointRepW (by
    rw [List.range_eq_range']
    exact pointRepW_c0)

set_option maxRecDepth 100000 in
private theorem turnPointW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 turnPointW i = turnPointWord i))=true := by
  decide +kernel

theorem turnPointW_tab : (fun w => if w<64 then FastTable.get 0 turnPointW w else turnPointWord w)=turnPointWord :=
  FastTable.tab_eq turnPointWord 64 0 turnPointW (by
    rw [List.range_eq_range']
    exact turnPointW_c0)

set_option maxRecDepth 100000 in
private theorem turnIdW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 turnIdW i = turnIdWord i))=true := by
  decide +kernel

theorem turnIdW_tab : (fun w => if w<64 then FastTable.get 0 turnIdW w else turnIdWord w)=turnIdWord :=
  FastTable.tab_eq turnIdWord 64 0 turnIdW (by
    rw [List.range_eq_range']
    exact turnIdW_c0)

set_option maxRecDepth 100000 in
private theorem turnVectorW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 turnVectorW i = turnVectorWord i))=true := by
  decide +kernel

theorem turnVectorW_tab : (fun w => if w<64 then FastTable.get 0 turnVectorW w else turnVectorWord w)=turnVectorWord :=
  FastTable.tab_eq turnVectorWord 64 0 turnVectorW (by
    rw [List.range_eq_range']
    exact turnVectorW_c0)

set_option maxRecDepth 100000 in
private theorem turnSlotW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 turnSlotW i = turnSlotWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem turnSlotW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 turnSlotW i = turnSlotWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem turnSlotW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 turnSlotW i = turnSlotWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem turnSlotW_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 turnSlotW i = turnSlotWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem turnSlotW_c4 : (List.range' 256 32).all
    (fun i => decide (FastTable.get 0 turnSlotW i = turnSlotWord i))=true := by
  decide +kernel

theorem turnSlotW_tab : (fun w => if w<288 then FastTable.get 0 turnSlotW w else turnSlotWord w)=turnSlotWord :=
  FastTable.tab_eq turnSlotWord 288 0 turnSlotW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 256 32 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 turnSlotW_c0 turnSlotW_c1) turnSlotW_c2) turnSlotW_c3) turnSlotW_c4))

set_option maxRecDepth 100000 in
private theorem angleCornerW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 angleCornerW i = angleCornerWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleCornerW_c1 : (List.range' 64 32).all
    (fun i => decide (FastTable.get 0 angleCornerW i = angleCornerWord i))=true := by
  decide +kernel

theorem angleCornerW_tab : (fun w => if w<96 then FastTable.get 0 angleCornerW w else angleCornerWord w)=angleCornerWord :=
  FastTable.tab_eq angleCornerWord 96 0 angleCornerW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 64 32 angleCornerW_c0 angleCornerW_c1))

set_option maxRecDepth 100000 in
private theorem angleIdW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 angleIdW i = angleIdWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleIdW_c1 : (List.range' 64 32).all
    (fun i => decide (FastTable.get 0 angleIdW i = angleIdWord i))=true := by
  decide +kernel

theorem angleIdW_tab : (fun w => if w<96 then FastTable.get 0 angleIdW w else angleIdWord w)=angleIdWord :=
  FastTable.tab_eq angleIdWord 96 0 angleIdW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 64 32 angleIdW_c0 angleIdW_c1))

set_option maxRecDepth 100000 in
private theorem slotAW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotAW_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 slotAW i = slotAWord i))=true := by
  decide +kernel

theorem slotAW_tab : (fun w => if w<1024 then FastTable.get 0 slotAW w else slotAWord w)=slotAWord :=
  FastTable.tab_eq slotAWord 1024 0 slotAW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 slotAW_c0 slotAW_c1) slotAW_c2) slotAW_c3) slotAW_c4) slotAW_c5) slotAW_c6) slotAW_c7) slotAW_c8) slotAW_c9) slotAW_c10) slotAW_c11) slotAW_c12) slotAW_c13) slotAW_c14) slotAW_c15))

set_option maxRecDepth 100000 in
private theorem slotBW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotBW_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 slotBW i = slotBWord i))=true := by
  decide +kernel

theorem slotBW_tab : (fun w => if w<1024 then FastTable.get 0 slotBW w else slotBWord w)=slotBWord :=
  FastTable.tab_eq slotBWord 1024 0 slotBW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 slotBW_c0 slotBW_c1) slotBW_c2) slotBW_c3) slotBW_c4) slotBW_c5) slotBW_c6) slotBW_c7) slotBW_c8) slotBW_c9) slotBW_c10) slotBW_c11) slotBW_c12) slotBW_c13) slotBW_c14) slotBW_c15))

set_option maxRecDepth 100000 in
private theorem slotEW_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem slotEW_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 slotEW i = slotEWord i))=true := by
  decide +kernel

theorem slotEW_tab : (fun w => if w<1024 then FastTable.get 0 slotEW w else slotEWord w)=slotEWord :=
  FastTable.tab_eq slotEWord 1024 0 slotEW (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 slotEW_c0 slotEW_c1) slotEW_c2) slotEW_c3) slotEW_c4) slotEW_c5) slotEW_c6) slotEW_c7) slotEW_c8) slotEW_c9) slotEW_c10) slotEW_c11) slotEW_c12) slotEW_c13) slotEW_c14) slotEW_c15))

set_option maxRecDepth 100000 in
private theorem angleDenV_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c20 : (List.range' 1280 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c21 : (List.range' 1344 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c22 : (List.range' 1408 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c23 : (List.range' 1472 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c24 : (List.range' 1536 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleDenV_c25 : (List.range' 1600 64).all
    (fun i => decide (FastTable.get 0 angleDenV i = angleDenVal i))=true := by
  decide +kernel

theorem angleDenV_tab : (fun w => if w<1664 then FastTable.get 0 angleDenV w else angleDenVal w)=angleDenVal :=
  FastTable.tab_eq angleDenVal 1664 0 angleDenV (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 1600 64 (FastTable.join _ 0 1536 64 (FastTable.join _ 0 1472 64 (FastTable.join _ 0 1408 64 (FastTable.join _ 0 1344 64 (FastTable.join _ 0 1280 64 (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 angleDenV_c0 angleDenV_c1) angleDenV_c2) angleDenV_c3) angleDenV_c4) angleDenV_c5) angleDenV_c6) angleDenV_c7) angleDenV_c8) angleDenV_c9) angleDenV_c10) angleDenV_c11) angleDenV_c12) angleDenV_c13) angleDenV_c14) angleDenV_c15) angleDenV_c16) angleDenV_c17) angleDenV_c18) angleDenV_c19) angleDenV_c20) angleDenV_c21) angleDenV_c22) angleDenV_c23) angleDenV_c24) angleDenV_c25))

set_option maxRecDepth 100000 in
private theorem angleXV_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c20 : (List.range' 1280 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c21 : (List.range' 1344 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c22 : (List.range' 1408 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c23 : (List.range' 1472 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c24 : (List.range' 1536 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleXV_c25 : (List.range' 1600 64).all
    (fun i => decide (FastTable.get 0 angleXV i = angleXVal i))=true := by
  decide +kernel

theorem angleXV_tab : (fun w => if w<1664 then FastTable.get 0 angleXV w else angleXVal w)=angleXVal :=
  FastTable.tab_eq angleXVal 1664 0 angleXV (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 1600 64 (FastTable.join _ 0 1536 64 (FastTable.join _ 0 1472 64 (FastTable.join _ 0 1408 64 (FastTable.join _ 0 1344 64 (FastTable.join _ 0 1280 64 (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 angleXV_c0 angleXV_c1) angleXV_c2) angleXV_c3) angleXV_c4) angleXV_c5) angleXV_c6) angleXV_c7) angleXV_c8) angleXV_c9) angleXV_c10) angleXV_c11) angleXV_c12) angleXV_c13) angleXV_c14) angleXV_c15) angleXV_c16) angleXV_c17) angleXV_c18) angleXV_c19) angleXV_c20) angleXV_c21) angleXV_c22) angleXV_c23) angleXV_c24) angleXV_c25))

set_option maxRecDepth 100000 in
private theorem angleYV_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c14 : (List.range' 896 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c15 : (List.range' 960 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c16 : (List.range' 1024 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c17 : (List.range' 1088 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c18 : (List.range' 1152 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c19 : (List.range' 1216 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c20 : (List.range' 1280 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c21 : (List.range' 1344 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c22 : (List.range' 1408 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c23 : (List.range' 1472 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c24 : (List.range' 1536 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem angleYV_c25 : (List.range' 1600 64).all
    (fun i => decide (FastTable.get 0 angleYV i = angleYVal i))=true := by
  decide +kernel

theorem angleYV_tab : (fun w => if w<1664 then FastTable.get 0 angleYV w else angleYVal w)=angleYVal :=
  FastTable.tab_eq angleYVal 1664 0 angleYV (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 1600 64 (FastTable.join _ 0 1536 64 (FastTable.join _ 0 1472 64 (FastTable.join _ 0 1408 64 (FastTable.join _ 0 1344 64 (FastTable.join _ 0 1280 64 (FastTable.join _ 0 1216 64 (FastTable.join _ 0 1152 64 (FastTable.join _ 0 1088 64 (FastTable.join _ 0 1024 64 (FastTable.join _ 0 960 64 (FastTable.join _ 0 896 64 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 angleYV_c0 angleYV_c1) angleYV_c2) angleYV_c3) angleYV_c4) angleYV_c5) angleYV_c6) angleYV_c7) angleYV_c8) angleYV_c9) angleYV_c10) angleYV_c11) angleYV_c12) angleYV_c13) angleYV_c14) angleYV_c15) angleYV_c16) angleYV_c17) angleYV_c18) angleYV_c19) angleYV_c20) angleYV_c21) angleYV_c22) angleYV_c23) angleYV_c24) angleYV_c25))

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
