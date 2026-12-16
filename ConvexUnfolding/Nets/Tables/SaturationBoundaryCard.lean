module

public import Init

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One boundary index per component

If every one of k components occurs among k boundary labels, two
different boundary indices cannot have the same label.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation

theorem boundary_label_inj (rs : List Nat) (k : Nat) (f : Nat → Nat) (hnd : rs.Nodup)
    (hlen : rs.length=k) (hsur : ∀ r∈rs, ∃ a, a<k ∧ f a=r)
    {a b : Nat} (ha : a<k) (hb : b<k) (he : f a=f b) : a=b := by
  apply Classical.byContradiction
  intro hne
  let keep := (List.range k).erase a
  have hsub : rs⊆keep.map f := by
    intro r hr
    obtain ⟨i,hi,hri⟩ := hsur r hr
    by_cases h : i=a
    · exact List.mem_map.mpr ⟨b,(List.mem_erase_of_ne (Ne.symm hne)).mpr (List.mem_range.mpr hb),
        he.symm.trans (h ▸ hri)⟩
    · exact List.mem_map.mpr ⟨i,(List.mem_erase_of_ne h).mpr (List.mem_range.mpr hi),hri⟩
  have hlen' := hnd.length_le_of_subset hsub
  change rs.length≤(((List.range k).erase a).map f).length at hlen'
  rw [List.length_map,List.length_erase_of_mem (List.mem_range.mpr ha),List.length_range,hlen] at hlen'
  omega

theorem boundary_fiber_one (rs : List Nat) (k : Nat) (f : Nat → Nat) (hnd : rs.Nodup)
    (hlen : rs.length=k) (hsur : ∀ r∈rs, ∃ a, a<k ∧ f a=r) (r : Nat) (hr : r∈rs) :
    ((List.range k).filter (fun a => f a==r)).length=1 := by
  obtain ⟨a,ha,hea⟩ := hsur r hr
  let xs := (List.range k).filter (fun j => f j==r)
  have hsub : xs⊆[a] := by
    intro i hi
    obtain ⟨hi0,hie⟩ := List.mem_filter.mp hi
    have hia := boundary_label_inj rs k f hnd hlen hsur (List.mem_range.mp hi0) ha
      ((eq_of_beq hie).trans hea.symm)
    simpa only [List.mem_singleton] using hia
  have hn : xs.Nodup := List.nodup_range.filter _
  have hlen' := hn.length_le_of_subset hsub
  have ha' : a∈xs := List.mem_filter.mpr ⟨List.mem_range.mpr ha,by simp [hea]⟩
  have hpos := List.length_pos_of_mem ha'
  change xs.length=1
  simp only [List.length_cons,List.length_nil] at hlen'
  omega

#print axioms boundary_label_inj
#print axioms boundary_fiber_one
end ConvexUnfolding.SectionK.Saturation
