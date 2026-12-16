module

public import ConvexUnfolding.Nets.Canonical.WTerminalContact
public import ConvexUnfolding.Nets.Canonical.WFiniteViewProof
public import ConvexUnfolding.Nets.Canonical.WStrongCheck
public import ConvexUnfolding.Nets.Canonical.ViewExpansion

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Canonical weak and strong view checks from the finite W developments
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section
set_option maxRecDepth 12000

theorem w_view_contacts_from_tables (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (tablesA : WContactTables (wLayoutA Ext.coeffHeight x src hx o hr))
    (tablesB : WContactTables (wLayoutB Ext.coeffHeight x src hx o hr))
    (part : List Nat) (hp : part∈parts x) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hX : Unfolding (canonicalInput x part) X)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x part) (viewPoint x (canonicalA x part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x part).length (DeterministicTreeChecker.parent (canonicalInput x part))
      (DeterministicTreeChecker.left (canonicalInput x part)) (DeterministicTreeChecker.right (canonicalInput x part))
      L (viewHeight x (canonicalA x part) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x part).length X L U (AdmW 4) C Γ) (hC : C<1/power 3500)
    (hΓ : Γ<wVScale*(rowMargin (srcT x)/2)) : StrongTreeChecker.StrongContact (canonicalInput x part) X := by
  have hparts : part=wPartA x ∨ part=wPartB x := by
    change part∈[wPartA x,wPartB x] at hp
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hp
  rcases hparts with rfl|rfl
  · let d := wLayoutA Ext.coeffHeight x src hx o hr
    let cert := tablesA
    intro i j hi hj hn
    obtain ⟨a,ha,ea⟩ := w_a_record_covered x src hx i hi
    obtain ⟨b,hb,eb⟩ := w_a_record_covered x src hx j hj
    have hne : a≠b := fun e => hn (ea.symm.trans (by simpa only [e] using eb))
    have hs := w_finite_views x src hx o d cert X L U hX hL hU C Γ hc hC hΓ a b ha hb hne
    have hh := (w_contact_original x src hx o d X L hL a b hs).1
    rwa [← ea,← eb]
  · let d := wLayoutB Ext.coeffHeight x src hx o hr
    let cert := tablesB
    intro i j hi hj hn
    rcases w_b_record_covered x src hx i hi with e|⟨a,ha,ea⟩ <;>
      rcases w_b_record_covered x src hx j hj with e'|⟨b,hb,eb⟩
    · exact False.elim (hn (e.symm.trans e'))
    · have hs := (w_terminal_contact Ext.coeffHeight x src hx o hr X L U hX hL hU C Γ hc hC b hb).2
      rw [← e,← eb]
      exact hs
    · have hs := (w_terminal_contact Ext.coeffHeight x src hx o hr X L U hX hL hU C Γ hc hC a ha).1
      rw [← ea,← e']
      exact hs
    · have hne : a≠b := fun e => hn (ea.symm.trans (by simpa only [e] using eb))
      have hs := w_finite_views x src hx o d cert X L U hX hL hU C Γ hc hC hΓ a b ha hb hne
      rw [← ea,← eb]
      exact (w_contact_original x src hx o d X L hL a b hs).1

theorem w_view_accepts_from_tables (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (tablesA : WContactTables (wLayoutA Ext.coeffHeight x src hx o hr))
    (tablesB : WContactTables (wLayoutB Ext.coeffHeight x src hx o hr))
    (part : List Nat) (hp : part∈parts x) :
    let M := Ext.viewMesh (Labels.mesh x) (srcN x) (Ext.retainedPairs (srcN x) CanB.e0) part
    StrongTarget.check M.1 M.2=true := by
  intro M
  let I := canonicalInput x part
  have hv := canonical_view_valid x src hx part hp
  have hi := canonical_input_valid x src hx part hp
  obtain ⟨X,L,U,hX,hL,hU,hT,_⟩ := view_reference_full_data x src hx o hr (canonicalA x part) (canonicalG x)
    (canonical_A_inside x src hx part hp) hv.1 hv.2 (canonical_count x src hx part hp).2.2
  have hg := w_canonical_thresholds x src hx o hr part hp
  have hs := w_view_contacts_from_tables x src hx o hr tablesA tablesB part hp X L U hX hL hU _ _ hT hg.1 hg.2
  exact w_mask_checked M.1 M.2 hv.1 hv.2 (w_tree_checked I hi X hX hs)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_view_accepts_from_tables
