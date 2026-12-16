module

public import ConvexUnfolding.Nets.Canonical.WPortHinge
public import ConvexUnfolding.Nets.Canonical.WPortSupport
public import ConvexUnfolding.Nets.Canonical.WContactRecords

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The terminal source face and the 49 physical faces of B
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section
set_option maxRecDepth 12000

private theorem w_terminal_frame_gram (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (L : Nat → Triangle Rat)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part)
      (viewPoint x (canonicalA x d.part) (canonicalG x) o) L) :
    RootGram (wPhysicalTriangle d.fc d.root) (wPullRecord (wRecord x d.part d.loc) d.order L d.root) :=
  rootGram_of_corner_metrics _ _
    (w_selected_record_metric x o d.part d.fc d.loc d.root (d.piece d.root) d.order (d.ordered _ d.rootLt)
      (full_view_record_lt x src hx d.part d.isPart _ (d.member _ d.rootLt)) L hL (d.footprint _ d.rootLt))

private theorem w_mark_key (I : DeterministicTreeChecker.Input) (f g : Nat) (i j : Fin 3)
    (h : top I f i.val=top I g j.val) : glueMask I f g i=true := by
  unfold glueMask
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  rcases MaskPermutation.fin3_cases j with rfl|rfl|rfl
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

private theorem w_inverse_sides (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (a b c d : Point Rat) (h : Opposite a b c d) :
    Opposite (inversePoint s t a) (inversePoint s t b) (inversePoint s t c) (inversePoint s t d) := by
  let e := orient t.a t.b t.c/orient s.a s.b s.c
  have he (v : Point Rat) : orient (inversePoint s t a) (inversePoint s t b) (inversePoint s t v)=e*orient a b v := by
    change det (sub (inversePoint s t b) (inversePoint s t a)) (sub (inversePoint s t v) (inversePoint s t a))=_
    rw [inversePoint_difference,inversePoint_difference]
    exact pullVector_det s t hd hg _ _
  unfold Opposite at h ⊢
  rw [he,he]
  rcases normalize_sign s t hd hg with h0|h0 <;> change e=_ at h0 <;> rw [h0] <;> rcases h with h|h <;> grind

theorem w_terminal_contact (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (hX : Unfolding (canonicalInput x (wPartB x)) X)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x (wPartB x)) (viewPoint x (canonicalA x (wPartB x)) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x (wPartB x)).length (DeterministicTreeChecker.parent (canonicalInput x (wPartB x)))
      (DeterministicTreeChecker.left (canonicalInput x (wPartB x))) (DeterministicTreeChecker.right (canonicalInput x (wPartB x)))
      L (viewHeight x (canonicalA x (wPartB x)) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x (wPartB x)).length X L U (AdmW 4) C Γ) (hC : C<1/power 3500)
    (g : Nat) (hg : g<49) :
    let I := canonicalInput x (wPartB x)
    let r := wRecord x (wPartB x) locB g
    let t := wTerminalRecord x
    ContactGlued (X r) (X t) (glueMask I r t) ∧ ContactGlued (X t) (X r) (glueMask I t r) := by
  intro I r t
  let d := wLayoutB H x src hx o hr
  let Y := wPhysicalDevelopment d L X
  let V := wPhysicalField d L U
  let R := wRecord x d.part d.loc
  let S := wPhysicalTriangle fcB 24
  let P := wPullRecord R d.order L 24
  let Z := inversePoint S P
  let T := wTerminalOrder x src hx
  let D := permute T.inverse (X t)
  let D' := mapTriangle Z D
  let A := wPullRecord R d.order X 24
  let key := fun (f : Nat) (i : Fin 3) => top I f i.val
  let pos := fun (f : Nat) => corner (X f)
  let M := fun i => glueMask I r t ((d.order g).inverse.index i)
  let N := fun i => glueMask I t r (T.inverse.index i)
  have hgeom : RootGram S P := w_terminal_frame_gram x src hx o d L hL
  have hK : wRespectsHinges I key := by
    have hv := canonical_input_valid x src hx d.part d.isPart
    intro f hh h
    exact ⟨top_hinge I hv f hh h 0 (Or.inl rfl),top_hinge I hv f hh h 1 (Or.inr rfl)⟩
  have hP : wRespectsHinges I pos := by
    intro f hh h
    obtain ⟨_,hp,hq⟩ := hX.1 f hh h
    exact ⟨hp,hq⟩
  have hterm {α : Type} (F : Nat → Fin 3 → α) (hF : wRespectsHinges I F) (k j : Fin 3)
      (he : (k=0 ∧ j=0) ∨ (k=2 ∧ j=1)) :
      wPickValue d F 24 k.val=F t (T.inverse.index j) := by
    have h := w_port_values x src hx F hF
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    · exact h.2
  have hend (i k j : Fin 3) (hm : wGlueB g i.val=wGlueB 24 k.val) (he : (k=0 ∧ j=0) ∨ (k=2 ∧ j=1)) :
      M i=true ∧ N j=true ∧ corner (Y g) i=corner D' j := by
    have hval {α : Type} (F : Nat → Fin 3 → α) (hF : wRespectsHinges I F) :
        F r ((d.order g).inverse.index i)=F t (T.inverse.index j) := by
      have h := w_selected_class x src hx o d wGlueB w_classes_b F hF g i.val 24 k.val hg (by change 24<49; decide) i.isLt k.isLt hm
      have heq := h.trans (hterm F hF k j he)
      change F (wRecord x d.part d.loc g) ((d.order g).inverse.index i)=F t (T.inverse.index j)
      simpa only [wPickValue,w_finite_corner] using heq
    have hk := hval key hK
    refine ⟨w_mark_key I r t _ _ hk,w_mark_key I t r _ _ hk.symm,?_⟩
    simp only [Y,wPhysicalDevelopment,inverseLayout,wPullRecord,D',D,corner_map,corner_permute]
    exact congrArg Z (hval pos hP)
  have hbase := w_port_values x src hx pos hP
  have hA : corner D' 0=corner (Y 24) 0 := congrArg Z hbase.1.symm
  have hB : corner D' 1=corner (Y 24) 2 := congrArg Z hbase.2.symm
  have hOpp := w_inverse_sides S P d.rootND hgeom _ _ _ _ (w_port_opposite x src hx X hX)
  change Opposite (corner (Y 24) 0) (corner (Y 24) 2) (corner (Y 24) 1) (corner D' 2) at hOpp
  rw [← hA,← hB] at hOpp
  have hp (i : Fin 3) (h : (g=0 ∧ i.val=0) ∨ (g=24 ∧ i.val=0)) :
      M i=true ∧ N 0=true ∧ corner (Y g) i=D'.a := by
    apply hend i 0 0 _ (Or.inl ⟨rfl,rfl⟩)
    change wGlueB g i.val=wGlueB 24 0
    rcases h with ⟨e0,e1⟩|⟨e0,e1⟩
    · simpa only [e0,e1] using w_port_copies.1
    · rw [e0,e1]
  have hq (i : Fin 3) (h : (g=25 ∧ i.val=0) ∨ (g=24 ∧ i.val=2)) :
      M i=true ∧ N 1=true ∧ corner (Y g) i=D'.b := by
    apply hend i 2 1 _ (Or.inr ⟨rfl,rfl⟩)
    change wGlueB g i.val=wGlueB 24 2
    rcases h with ⟨e0,e1⟩|⟨e0,e1⟩
    · simpa only [e0,e1] using w_port_copies.2
    · rw [e0,e1]
  have hc' := w_port_contacts Y V C Γ (w_selected_cort x src hx o d X L U hL hU C Γ hc) hC
    g hg D' M N hA hB hOpp hp hq
  constructor
  · apply (Strong.Restrict.contact_permute (d.order g).inverse T.inverse _ _ _).mp
    exact (contact_map Z (w_inverse_combination S P) (w_inverse_inj S P d.rootND hgeom) _ _ _).mp hc'.1
  · apply (Strong.Restrict.contact_permute T.inverse (d.order g).inverse _ _ _).mp
    exact (contact_map Z (w_inverse_combination S P) (w_inverse_inj S P d.rootND hgeom) _ _ _).mp hc'.2

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_terminal_contact
