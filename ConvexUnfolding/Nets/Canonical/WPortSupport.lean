module

public import ConvexUnfolding.Nets.Canonical.WTerminalPort
public import ConvexUnfolding.Nets.Canonical.WRawHinge
public import ConvexUnfolding.Nets.Canonical.WMovingAxis
public import ConvexUnfolding.Nets.Canonical.WGluedClassData
public import ConvexUnfolding.Nets.Canonical.WTwoSidedContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual support of B at its missing terminal source triangle
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def wPortVector (Y : Nat → Triangle Rat) := sub (corner (Y 24) 0) (corner (Y 24) 2)

theorem w_port_strict (Y : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hc : CorTF 49 Y (wPhysicalTriangle fcB) U (AdmW 4) C Γ) (hC : C<1/power 3500)
    (f : Nat) (k : Fin 3) (hf : f<49) (hn : ¬wPortBase f k.val) :
    0<side (wPortVector Y) (corner (Y 24) 0) (corner (Y f) k) := by
  have h := (w_terminal_gap f k.val hf k.isLt).resolve_right hn
  have hpos : C<1/4 := by
    have hh : (1/power 3500:Rat)≤1/4 := by decide +kernel
    grind
  apply w_cort_moving 49 Y (wPhysicalTriangle fcB) U C Γ hc 24 f (by decide) hf 0 k 2 0
  apply Or.inl
  unfold wMovingValue
  simp only [w_phys_corner]
  have h0 : wFlatPoint fcB 24 0=(0,0) := w_port_corners.2.1
  have h2 : wFlatPoint fcB 24 2=(1,0) := w_port_corners.2.2.2
  rw [h0,h2]
  unfold wFlatPoint det sub
  grind

theorem w_port_copies : wGlueB 0 0=wGlueB 24 0 ∧ wGlueB 25 0=wGlueB 24 2 := by decide +kernel

private theorem w_port_line (o p : Point Rat) : side (sub o p) o o=0 ∧ side (sub o p) o p=0 := by
  unfold side det sub
  grind

theorem w_port_contacts (Y : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hc : CorTF 49 Y (wPhysicalTriangle fcB) U (AdmW 4) C Γ) (hC : C<1/power 3500)
    (f : Nat) (hf : f<49) (t : Triangle Rat) (M N : Fin 3 → Bool)
    (h0 : t.a=corner (Y 24) 0) (h2 : t.b=corner (Y 24) 2)
    (hop : CanonicalTreeUnfolding.Opposite t.a t.b (corner (Y 24) 1) t.c)
    (hleft : ∀ k : Fin 3, ((f=0 ∧ k.val=0) ∨ (f=24 ∧ k.val=0)) → M k=true ∧ N 0=true ∧ corner (Y f) k=t.a)
    (hright : ∀ k : Fin 3, ((f=25 ∧ k.val=0) ∨ (f=24 ∧ k.val=2)) → M k=true ∧ N 1=true ∧ corner (Y f) k=t.b) :
    ContactGlued (Y f) t M ∧ ContactGlued t (Y f) N := by
  let E := wPortVector Y
  let o := corner (Y 24) 0
  have ha : side E o t.a=0 := h0 ▸ (w_port_line _ _).1
  have hb : side E o t.b=0 := h2 ▸ (w_port_line _ _).2
  have hthird := w_port_strict Y U C Γ hc hC 24 1 (by decide) (by decide)
  have rev (z : Point Rat) : side E o z= -orient t.a t.b z := by
    rw [h0,h2]
    unfold side E o wPortVector det orient sub
    grind
  have htc : side E o t.c<0 := by
    change 0<side E o (corner (Y 24) 1) at hthird
    rw [rev] at hthird ⊢
    unfold CanonicalTreeUnfolding.Opposite at hop
    rcases hop with h|h <;> grind
  have hs (k : Fin 3) : 0≤side E o (corner (Y f) k) := by
    by_cases h : wPortBase f k.val
    · rcases h with h|h
      · rw [(hleft k h).2.2,ha]; exact Rat.le_refl
      · rw [(hright k h).2.2,hb]; exact Rat.le_refl
    · exact Rat.le_of_lt (w_port_strict Y U C Γ hc hC f k hf h)
  have ht (k : Fin 3) : side E o (corner t k)≤0 := by
    rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl
    · change side E o t.a≤0; rw [ha]; exact Rat.le_refl
    · change side E o t.b≤0; rw [hb]; exact Rat.le_refl
    · exact Rat.le_of_lt htc
  have heq (i j : Fin 3) : side E (corner t i) (corner (Y f) j)=
      side E o (corner (Y f) j)-side E o (corner t i) := by unfold side det sub; grind
  have hc' := w_two_sided_contact E t (Y f) N M
    (fun i j => N i=true ∧ M j=true ∧ corner t i=corner (Y f) j) (fun _ _ h => h)
    (fun i j => by rw [heq]; have := hs j; have := ht i; grind)
    (Or.inr (fun i j hh => by
      rw [heq] at hh
      have h := ht i
      by_cases hp : wPortBase f j.val
      · rcases hp with hp|hp
        · have h := hleft j hp
          exact ⟨0,h.2.1,h.1,h.2.2.symm⟩
        · have h := hright j hp
          exact ⟨1,h.2.1,h.1,h.2.2.symm⟩
      · have h := w_port_strict Y U C Γ hc hC f j hf hp
        change 0<side E o (corner (Y f) j) at h
        grind))
  exact hc'.symm

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_port_contacts
