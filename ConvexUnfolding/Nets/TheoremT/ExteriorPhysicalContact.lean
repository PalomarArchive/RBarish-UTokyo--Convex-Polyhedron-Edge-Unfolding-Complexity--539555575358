module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalRows
public import ConvexUnfolding.Nets.Tables.ReliefPacketSelected
public import ConvexUnfolding.Nets.TheoremT.ExteriorPairDecisions

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Signed finite-height margins for the actual exterior contact field

The preliminary and final row libraries are matched by the two-pass theorem.
The actual-layout determinant is evaluated at a shared physical corner.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open ConvexUnfolding.RationalDevelopmentCertificate
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.SourceMassBounds

noncomputable section

theorem reference_x1_value (x e : W) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference coeffHeight x=some o) :
    Ext.x1 coeffHeight x e=x1Of (refP o) (refH o) nuC circumC (srcN x) e := by
  unfold Ext.x1
  rw [href]
  rfl

theorem actual_nominal_gap (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference coeffHeight x=some o) (e : W) (hlen : e.length=2697)
    (hd : decode (srcN x) e=true) (he : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r)
    (hne : rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r≠0) :
    let a := rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r
    radius (rowGapExponent (coeffHeight x))≤a ∨ a≤ -radius (rowGapExponent (coeffHeight x)) := by
  obtain ⟨o0,ho0,_⟩ := Con.preliminary_isSome x src hx
  have hc := (twoPasses coeffHeight x o0 o ho0 href e hlen hd).1
  unfold Eligible at he
  unfold IsRow at hr
  rw [hc] at he hr
  exact SectionK.ReliefPackets.selected_gap_of_nonzero x src hx o0 o ho0 href e hlen hd he f g r hr hne

theorem finite_row_matching (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (a b : Rat) (herr : Bounded (a-b) (1984*massBudget (srcT x) (compressionBits (coeffHeight x))))
    (hgap : radius (rowGapExponent (coeffHeight x))≤b ∨ b≤ -radius (rowGapExponent (coeffHeight x))) :
    (0<b ∧ rowGap x<a) ∨ (b<0 ∧ a< -rowGap x) := by
  have hs := row_reserve_transport1984 (srcN x) (srcT x) (coeffHeight x)
    (by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx) a b herr
  have hp := radius_pos (rowGapExponent (coeffHeight x))
  rcases hgap with h|h
  · exact Or.inl ⟨by grind,hs.1 h⟩
  · exact Or.inr ⟨by grind,hs.2 h⟩

theorem forward_signed_contact_rows (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : ConvexUnfolding.SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hbound : ConvexUnfolding.SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ (o : SectionD.BinarySourceAssembly.Output) (s t : Triangle Rat) (ord : Nat → Order),
      Con.reference coeffHeight x=some o ∧ Nondegenerate s ∧ RootGram s t ∧
      (∀ f, f<1797 → ∀ k : Fin 3, corner (Lay (exteriorTreeFace x m f)) ((ord f).index k)=
        normalize s t (tableCorner (refP o) (srcN x) e f k)) ∧
      let χ := orient t.a t.b t.c/orient s.a s.b s.c
      (χ=1 ∨ χ= -1) ∧ (Eligible (refP o) (srcN x) e → ∀ f g r, IsRow (refP o) (srcN x) e f g r →
        let b := rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r
        let a := χ*det2 (linearNormalize s t r.2.2)
          (sub2 (V (exteriorTreeFace x m g) ((ord g).index (rowCorner r.2.1)))
                (V (exteriorTreeFace x m f) ((ord f).index (rowCorner r.1))))
        b≠0 → (0<b ∧ rowGap x<a) ∨ (b<0 ∧ a< -rowGap x)) := by
  obtain ⟨o,s,t,ord,href,hs,hg,hp,hsgn,hrows⟩ := forward_physical_rows x src e σ β hf Lay V hbound
  refine ⟨o,s,t,ord,href,hs,hg,hp,hsgn,?_⟩
  intro he f g r hr
  dsimp only
  intro hne
  have hlen : e.length=2697 := by
    apply Classical.byContradiction
    intro hn
    have hd := hf.2.1
    rw [Ext.decode_length _ _ hn] at hd
    exact Bool.false_ne_true hd
  exact finite_row_matching x src hf.1 _ _ (hrows f g r hr)
    (actual_nominal_gap x src hf.1 o href e hlen hf.2.1 he f g r hr hne)

theorem accepted_signed_contact_rows (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : ConvexUnfolding.SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hx1 : Ext.x1 coeffHeight x e=true)
    (hbound : ConvexUnfolding.SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ (o : SectionD.BinarySourceAssembly.Output) (s t : Triangle Rat) (ord : Nat → Order),
      Con.reference coeffHeight x=some o ∧ Nondegenerate s ∧ RootGram s t ∧
      (∀ f, f<1797 → ∀ k : Fin 3, corner (Lay (exteriorTreeFace x m f)) ((ord f).index k)=
        normalize s t (tableCorner (refP o) (srcN x) e f k)) ∧
      let χ := orient t.a t.b t.c/orient s.a s.b s.c
      (χ=1 ∨ χ= -1) ∧ (∀ f g r, IsRow (refP o) (srcN x) e f g r →
        let b := rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r
        let a := χ*det2 (linearNormalize s t r.2.2)
          (sub2 (V (exteriorTreeFace x m g) ((ord g).index (rowCorner r.2.1)))
                (V (exteriorTreeFace x m f) ((ord f).index (rowCorner r.1))))
        (0<b ∧ rowGap x<a) ∨ (b<0 ∧ a< -rowGap x)) := by
  obtain ⟨o,s,t,ord,href,hs,hg,hp,hsgn,hrows⟩ := forward_signed_contact_rows x src e σ β hf Lay V hbound
  refine ⟨o,s,t,ord,href,hs,hg,hp,hsgn,?_⟩
  have hP := actual_footprint coeffHeight x src hf.1 o href
  have hN := Val.srcN_pos x src hf.1
  have hx1' : x1Of (refP o) (refH o) nuC circumC (srcN x) e=true := by
    exact (reference_x1_value x e o href).symm.trans hx1
  have he := SectionK.ExteriorX1.accepted_eligible _ _ _ _ _ hN _ hP hf.2.1 hx1'
  intro f g r hr
  exact hrows he f g r hr (SectionK.ExteriorX1.accepted_row_nonzero _ _ _ _ _ hN _ hP hf.2.1 hx1' f g r hr)

theorem endpoint_contact_determinants (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (f g : Nat) (a b c w : Rat × Rat × Rat)
    (hw : w=a ∨ w=b) (hc : carry (Lay g) c=carry (Lay f) w) :
    Dval Lay f g a b c=0 ∧ D1val Lay V f g a b c=
      det (sub (carry (Lay f) b) (carry (Lay f) a))
        (sub (carry (cornerTri V g) c) (carry (cornerTri V f) w)) := by
  rcases hw with rfl|rfl
  · exact contact_determinants Lay V _ _ _ _ _ hc
  · constructor <;> simp only [Dval,D1val,hc,det,sub] <;> grind

#print axioms accepted_signed_contact_rows
#print axioms forward_signed_contact_rows
#print axioms endpoint_contact_determinants
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
