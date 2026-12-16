module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalOverlap
public import ConvexUnfolding.Nets.TheoremT.ExteriorClassifierDisjoint
public import ConvexUnfolding.Nets.TheoremT.ExteriorStrictCertificate
public import ConvexUnfolding.Nets.Strong.StrongRestrict

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# U(b) certificates for every flat-disjoint pair in the actual exterior records
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib.H2W ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdB
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ExteriorOverlap
open ConvexUnfolding.SectionI.Strong.Restrict ConvexUnfolding.SectionI.Strong.ClosedContact

noncomputable section

theorem forward_disjoint_certificate (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f g : Nat) (hf : f<1797) (hg : g<1797)
    (hclass : classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g)=.disjoint) :
    let fi := exteriorTreeFace x (FwdC.fwd (Labels.mesh x) x e σ β)
    CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) ∨
    CertAny Lay V (AdmW 4) (fi g) (fi f) (sideGap x) (rowGap x) := by
  let m := FwdC.fwd (Labels.mesh x) x e σ β
  let fi := exteriorTreeFace x m
  let q := nominalLayout (refP o) (srcN x) e
  obtain ⟨o',s,t,ord,href',hs,hG,hpos,_⟩ := forward_physical_rows x src e σ β hfwd Lay V hD.2
  have oo : o'=o := Option.some.inj (href'.symm.trans href)
  subst o'
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  have hP := actual_footprint coeffHeight x src hx o href
  have hi (a : Nat) (ha : a<1797) : fi a<CT.trF (Labels.mesh x) m := exterior_tree_lt x src hx m hr a ha
  obtain ⟨_,_,_,_,hccw,hAU,_⟩ := hD.1
  let S := fun p => ∃ z, Grid latticeDen z ∧ normalize s t z=p
  have h3 : TripleReserve S (sideGap x) := by
    intro a b c ha hb hc h
    have h4 := image_side_reserve _ _ (lattice_side_reserve x) s t hs hG
    exact h4 b a c a hb ha hc ha h
  have hmem (a : Nat) (ha : a<1797) (w : Wt) (hw : w∈U3) : S (carry (Lay (fi a)) w) :=
    placed_unit_lattice _ _ _ hP _ _ _ _ _ hpos a ha w hw
  change classifyPair (corners3 (q f)) (corners3 (q g))=.disjoint at hclass
  refine closed_disjoint_cert Lay V (AdmW 4) _ _ S h3 hAU (fi f) (fi g) ?_ (hccw _ (hi f hf)).2 (hccw _ (hi g hg)).2 ?_
  · intro i hh w hw
    rcases hh with rfl|rfl
    · exact hmem _ hf w hw
    · exact hmem _ hg w hw
  · intro p hpf hpg
    have lift (a : Nat) (ha : a<1797) (hp : TriangleSemantics.Closed (Lay (fi a)) p) :
        ∃ y, TriangleSemantics.Closed (q a) y ∧ normalize s t y=p := by
      apply (closed_map _ (normalize_combination s t) (q a) _).mp
      rw [←ordered_placed_shape _ _ _ _ _ _ _ _ hpos a ha]
      exact (closed_permute (ord a) _ _).mpr hp
    obtain ⟨a,ha,ea⟩ := lift f hf hpf
    obtain ⟨b,hb,eb⟩ := lift g hg hpg
    obtain rfl : a=b := normalize_injective s t hs hG _ _ (ea.trans eb.symm)
    exact classifier_disjoint_closed _ _ hclass _ ha hb

#print axioms forward_disjoint_certificate
end
end ConvexUnfolding.SectionK.ExteriorSAT
