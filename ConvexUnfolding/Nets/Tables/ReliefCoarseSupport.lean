module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseChordData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A directed hinge carries at most one signed generator
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.ReliefWalk

def supportCheck (i j : Nat) : Bool := (positive i).all fun e =>
  (i==j || !(positive j).contains e) && !(positive j).contains (flip e)

private theorem supports_checked : (List.range 29).all (fun i => (List.range 29).all (supportCheck i))=true := by
  decide +kernel

theorem support_unique (i j : Nat) (hi : i<29) (hj : j<29) (e : Edge) (he : e∈positive i) :
    (e∈positive j → i=j) ∧ flip e∉positive j := by
  have ha := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp supports_checked i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)) e he
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.contains_eq_mem,decide_eq_false_iff_not] at ha
  exact ⟨fun h => ha.1.resolve_right fun h' => h' h,ha.2⟩

theorem pos_index_iff (a b i : Nat) : positiveIndex a b=some i ↔ i<29 ∧ (a,b)∈positive i := by
  let pred := fun t => decide ((a,b)∈positive t)
  change (List.range 29).find? pred=some i ↔ _
  constructor
  · intro h
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h),of_decide_eq_true (List.find?_some (p:=pred) h)⟩
  · rintro ⟨hi,he⟩
    cases hv : (List.range 29).find? pred with
    | none => exact False.elim ((List.find?_eq_none.mp hv i (List.mem_range.mpr hi)) (decide_eq_true he))
    | some j =>
      have hj := List.mem_range.mp (List.mem_of_find?_eq_some hv)
      have hmem : (a,b)∈positive j := of_decide_eq_true (List.find?_some (p:=pred) hv)
      exact congrArg some ((support_unique j i hj hi _ hmem).1 he)

theorem negative_iff (e : Edge) (i : Nat) : e∈negative i ↔ flip e∈positive i := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact hf
  · intro h
    exact List.mem_map.mpr ⟨flip e,h,rfl⟩

theorem index_negative_none (a b i : Nat) (h : positiveIndex a b=some i) : positiveIndex b a=none := by
  cases hr : positiveIndex b a with
  | none => rfl
  | some k =>
    obtain ⟨hi,hi'⟩ := (pos_index_iff _ _ _).mp h
    obtain ⟨hk,hk'⟩ := (pos_index_iff _ _ _).mp hr
    exact False.elim ((support_unique i k hi hk _ hi').2 hk')

#print axioms support_unique
#print axioms pos_index_iff
end ConvexUnfolding.SectionK.ReliefPackets.Winding
