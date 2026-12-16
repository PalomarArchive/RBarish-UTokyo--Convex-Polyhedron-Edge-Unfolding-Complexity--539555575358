module
public import ConvexUnfolding.Nets.Tables.ReliefPagedWordsAll
public import ConvexUnfolding.Nets.Tables.ReliefContactKeySound
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegralBinding

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every paged access agrees with the original fixed array
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

theorem geometryWord_eq (t w : Nat) (ht : t<4) :
    geometryWord t w=(flatWords t)[w]?.getD 0 := by
  unfold geometryWord
  split
  · rename_i hw
    have htop : wordCount t≤1180 := by
      rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> decide
    have checked := List.all_eq_true.mp (reliefpagedwords_valid w (by omega)) t (List.mem_range.mpr ht)
    simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at checked
    exact checked.resolve_left (by omega)
  · rfl

theorem geometryGet_eq (t bits i : Nat) (ht : t<4) : geometryGet t bits i=packed (flatWords t) bits i := by
  simp only [geometryGet,packed,geometryWord_eq t (i/32) ht,FastTable.ag_array]

theorem quickDir_eq (i : Nat) : quickDir i=dirOf i := geometryGet_eq _ _ _ (by decide)
theorem quickAngle_eq (i : Nat) : quickAngle i=angleOf i := congrArg (·/2) (geometryGet_eq 1 15 i (by decide))
theorem quickPositive_eq (i : Nat) : quickPositive i=forwardPositive i :=
  congrArg (fun u : Nat => u%2==1) (geometryGet_eq 1 15 i (by decide))
theorem quickCorner_eq (i : Nat) : quickCorner i=packed vertexCorners 16 i := geometryGet_eq _ _ _ (by decide)
theorem quickStart_eq (i : Nat) : quickStart i=packed vertexStart 16 i := geometryGet_eq _ _ _ (by decide)

theorem quickCaseSupported_eq (a b : Nat) (first : Bool) (k : Nat) :
    quickCaseSupported a b first k=fastCaseSupported a b first k := by
  unfold quickCaseSupported fastCaseSupported
  rw [show quickAngle=angleOf from funext quickAngle_eq,show quickPositive=forwardPositive from funext quickPositive_eq]

theorem quickKey_eq (a b e c : Nat) : quickKey a b e c=fastKey a b e c := by
  simp only [quickKey,fastKey,quickDir_eq]

#print axioms quickKey_eq
end ConvexUnfolding.SectionK.ReliefPackets.Winding
