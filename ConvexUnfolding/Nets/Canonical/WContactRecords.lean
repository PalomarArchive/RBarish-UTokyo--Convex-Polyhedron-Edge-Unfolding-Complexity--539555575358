module

public import ConvexUnfolding.Nets.Canonical.WRecordValues
public import ConvexUnfolding.Nets.Strong.StrongRestrict

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transferring W contacts back to the literal strong tree checker
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker ConvexUnfolding.SectionJ.Development

noncomputable section

theorem w_inverse_combination (s t : Triangle Rat) : PreservesCombinations (inversePoint s t) := by
  intro q a b c h
  exact (carry_inversePoint s t q (a,b,c) h).symm

theorem w_inverse_inj (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (x y : Point Rat) (e : inversePoint s t x=inversePoint s t y) : x=y := by
  have hh := pullVector_dot s t hd hg (sub x y) (sub x y)
  simp only [← inversePoint_difference,e] at hh
  have hz : dot (sub (inversePoint s t y) (inversePoint s t y)) (sub (inversePoint s t y) (inversePoint s t y))=0 := by
    unfold dot sub
    grind
  rw [hz] at hh
  exact (sub_zero_iff x y).mp ((sq_zero_iff (sub x y)).mp hh.symm)

theorem w_contact_original (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (X L : Nat → Triangle Rat)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (a b : Nat) (hc : wContactBoth d X L a b) :
    let r := wRecord x d.part d.loc
    ContactGlued (X (r a)) (X (r b)) (glueMask (canonicalInput x d.part) (r a) (r b)) ∧
    ContactGlued (X (r b)) (X (r a)) (glueMask (canonicalInput x d.part) (r b) (r a)) := by
  intro r
  let P := wPhysicalTriangle d.fc
  let Q := wPullRecord r d.order L
  let Z := inversePoint (P d.root) (Q d.root)
  have hg : RootGram (P d.root) (Q d.root) := rootGram_of_corner_metrics _ _
    (w_selected_record_metric x o d.part d.fc d.loc d.root (d.piece d.root) d.order (d.ordered _ d.rootLt)
      (full_view_record_lt x src hx d.part d.isPart _ (d.member _ d.rootLt)) L hL (d.footprint _ d.rootLt))
  have pair (g f : Nat) (hp : ContactGlued (wPhysicalDevelopment d L X g) (wPhysicalDevelopment d L X f)
      (wPhysicalMark d g f)) :
      ContactGlued (X (r g)) (X (r f)) (glueMask (canonicalInput x d.part) (r g) (r f)) := by
    apply (Strong.Restrict.contact_permute (d.order g).inverse (d.order f).inverse _ _ _).mp
    exact (contact_map Z (w_inverse_combination _ _) (w_inverse_inj _ _ d.rootND hg) _ _ _).mp hp
  exact ⟨pair a b hc.1,pair b a hc.2⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_contact_original
