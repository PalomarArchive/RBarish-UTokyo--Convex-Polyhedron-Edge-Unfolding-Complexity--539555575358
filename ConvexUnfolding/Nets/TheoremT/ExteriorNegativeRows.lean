module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalContact
public import ConvexUnfolding.Nets.TheoremT.ExteriorTightAxes

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common entering corner for both negative-row branches of the decoded test
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.ExteriorX1

noncomputable section

def contactAt (a b : List Q2) (p d : Q2) : Row := (a.idxOf p,b.idxOf p,d)

theorem negative_contact_corner (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (a : Row → Rat)
    (h : (∃ R, classifyPair (corners3 s) (corners3 t)=.point R ∧ ∀w∈R, a w<0) ∨
      (∃ R, classifyPair (corners3 s) (corners3 t)=.edge R ∧ ∃w∈R, a w<0)) :
    ∃ p, p∈corners3 s ∧ p∈corners3 t ∧ ∀ d∈axisDirections (corners3 s) (corners3 t),
      let w := contactAt (corners3 s) (corners3 t) p d
      w∈contactRows (classifyPair (corners3 s) (corners3 t)) ∧ a w<0 := by
  rcases h with ⟨R,hc,hh⟩|⟨R,hc,w,hm,hh⟩
  · obtain ⟨p,hp,hq,_,he⟩ := point_contact_shape _ _ R hc
    refine ⟨p,hp,hq,?_⟩
    intro d hd
    have hm : contactAt (corners3 s) (corners3 t) p d∈R := he ▸ List.mem_map.mpr ⟨d,hd,rfl⟩
    exact ⟨by rw [hc]; exact hm,hh _ hm⟩
  · obtain ⟨p,r,d,hne,hp,hq,hr,hs',hd,_,he⟩ := edge_contact_shape _ _ R hc
    have at_d (z : Q2) (h1 : z∈corners3 s) (h2 : z∈corners3 t)
        (hw : contactAt (corners3 s) (corners3 t) z d∈R) (hn : a (contactAt (corners3 s) (corners3 t) z d)<0) :
        ∀ d'∈axisDirections (corners3 s) (corners3 t), let r' := contactAt (corners3 s) (corners3 t) z d'
          r'∈contactRows (classifyPair (corners3 s) (corners3 t)) ∧ a r'<0 := by
      intro d' hd'
      obtain rfl : d'=d := common_edge_axes_equal s t hs ht p r ⟨hp,hq⟩ ⟨hr,hs'⟩ hne d' d hd' hd
      exact ⟨by rw [hc]; exact hw,hn⟩
    rw [he] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact ⟨p,hp,hq,at_d p hp hq (by rw [he]; exact List.mem_cons_self) hh⟩
    · exact ⟨r,hr,hs',at_d r hr hs' (by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self) hh⟩

set_option maxRecDepth 6000 in
theorem forward_negative_corner (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField)
    (hD : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (he : Eligible (refP o) (srcN x) e)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (ha : inBOf (srcN x) e f=false) (hb : inBOf (srcN x) e g=true)
    (hneg : let cl := classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g)
      let a := rowValue (refP o) (refH o) nuC circumC (srcN x) e f g
      (∃R, cl=.point R ∧ ∀w∈R, a w<0) ∨ (∃R, cl=.edge R ∧ ∃w∈R, a w<0)) :
    let fi := exteriorTreeFace x (FwdC.fwd (Labels.mesh x) x e σ β)
    let q := nominalLayout (refP o) (srcN x) e
    ∃ (s t : Triangle Rat) (ord : Nat → Order) (p : Q2), Nondegenerate s ∧ RootGram s t ∧
      (∀ a, a<1797 → ∀ k : Fin 3, corner (Lay (fi a)) ((ord a).index k)=
        normalize s t (tableCorner (refP o) (srcN x) e a k)) ∧
      p∈corners3 (q f) ∧ p∈corners3 (q g) ∧
      ∀ d∈axisDirections (corners3 (q f)) (corners3 (q g)),
        let idx := fun a => (ord a).index (rowCorner ((corners3 (q a)).idxOf p))
        (orient t.a t.b t.c/orient s.a s.b s.c)*
          det2 (linearNormalize s t d) (sub2 (V (fi g) (idx g)) (V (fi f) (idx f)))< -rowGap x := by
  let P := refP o
  let N := srcN x
  let q := nominalLayout P N e
  have hP := actual_footprint coeffHeight x src hfwd.1 o href
  have hpos (z : Nat) (hz : z<1797) : Counterclockwise (q z) := nominal_layout_positive P N e hP hfwd.2.1 z hz
  obtain ⟨p,hp,hq,haxes⟩ := negative_contact_corner (q f) (q g) (hpos f hf) (hpos g hg)
    (rowValue P (refH o) nuC circumC N e f g) hneg
  obtain ⟨o',s,t,ord,href',hs,hG,hpl,_,hrows⟩ := forward_signed_contact_rows x src e σ β hfwd Lay V hD
  have oo : o'=o := Option.some.inj (href'.symm.trans href)
  subst o'
  refine ⟨s,t,ord,p,hs,hG,hpl,hp,hq,?_⟩
  intro d hd
  obtain ⟨hm,hn⟩ := haxes d hd
  let w := contactAt (corners3 (q f)) (corners3 (q g)) p d
  have hr := cross_pair_row P N e f g w hf hg ha hb hm
  rcases hrows he f g w hr (Rat.ne_of_lt hn) with hh|hh
  · exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt hh.1)) hn)
  · exact hh.2

#print axioms negative_contact_corner
#print axioms forward_negative_corner
end
end ConvexUnfolding.SectionK.ExteriorSAT
