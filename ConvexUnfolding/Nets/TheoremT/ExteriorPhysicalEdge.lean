module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalContact
public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalDisjoint
public import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeCertificate
public import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeDirection
public import ConvexUnfolding.Nets.TheoremT.ExteriorContactFrames

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A literal accepted full-edge contact gives a certificate in the developed tree
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdB
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ExteriorOverlap
open ConvexUnfolding.SectionK.ExteriorX1

noncomputable section

set_option maxRecDepth 4096 in
theorem forward_edge_certificate (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hx1 : Ext.x1 coeffHeight x e=true)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f g : Nat) (hf : f<1797) (hg : g<1797)
    (ha : inBOf (srcN x) e f=false) (hb : inBOf (srcN x) e g=true) (R : List Row)
    (hclass : classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g)=.edge R) :
    let fi := exteriorTreeFace x (FwdC.fwd (Labels.mesh x) x e σ β)
    CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) := by
  let m := FwdC.fwd (Labels.mesh x) x e σ β
  let fi := exteriorTreeFace x m
  let N := srcN x
  let P := refP o
  let q := nominalLayout P N e
  obtain ⟨o',s,t,ord,href',hs,hG,hpos,hχ,hrows⟩ := accepted_signed_contact_rows x src e σ β hfwd Lay V hx1 hD.2
  have oo : o'=o := Option.some.inj (href'.symm.trans href)
  subst o'
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  have hP := actual_footprint coeffHeight x src hx o href
  have hi (a : Nat) (ha : a<1797) : fi a<CT.trF (Labels.mesh x) m := exterior_tree_lt x src hx m hr a ha
  obtain ⟨_,_,_,_,hccw,hAU,_⟩ := hD.1
  have hct (a : Nat) (ha : a<1797) : Counterclockwise (q a) := nominal_layout_positive P N e hP hd a ha
  have hx1' : x1Of P (refH o) nuC circumC N e=true := by exact (reference_x1_value x e o href).symm.trans hx1
  have hacc := accepted_pair P (refH o) nuC circumC N (Val.srcN_pos x src hx) e hP hd hx1' f g hf hg ha hb
  rw [hclass] at hacc
  have hpositive := (accepted_edge_iff _ _).mp hacc
  change classifyPair (corners3 (q f)) (corners3 (q g))=.edge R at hclass
  obtain ⟨p,r,d,hne,hpf,hpg,hrf,hrg,haxis,hpar,hR⟩ := edge_contact_shape _ _ R hclass
  obtain ⟨sg,hsg,hdir⟩ := full_axis_direction _ _ (hct f hf) (hct g hg) p r d ⟨hpf,hpg⟩ ⟨hrf,hrg⟩ hne haxis hpar
  let χ := orient t.a t.b t.c/orient s.a s.b s.c
  let ξ := χ*sg
  have hξ : ξ=1 ∨ ξ= -1 := by unfold ξ χ; rcases hχ with h|h <;> rcases hsg with hh|hh <;> rw [h,hh] <;> decide +kernel
  let idx := fun a z => (ord a).index (rowCorner ((corners3 (q a)).idxOf z))
  have pl (a : Nat) (ha : a<1797) (k : Fin 3) :
      corner (Lay (fi a)) ((ord a).index k)=normalize s t (corner (q a) k) := by
    rw [nominal_corner_table]; exact hpos a ha k
  have pi (a : Nat) (ha : a<1797) (z : Q2) (hz : z∈corners3 (q a)) :
      corner (Lay (fi a)) (idx a z)=normalize s t z := (pl a ha _).trans (congrArg _ (located_index _ _ hz))
  have ps := (axis_support _ _ (hct f hf) (hct g hg) d haxis).2
  have side (a : Nat) (ha : a<1797) (k : Fin 3) :
      let l := (ord a).inverse.index k
      ξ*orient (corner (Lay (fi f)) (idx f p)) (corner (Lay (fi f)) (idx f r)) (corner (Lay (fi a)) k)=
        projection (-d.2) d.1 (corner (q a) l)-projection (-d.2) d.1 p := by
    let l := (ord a).inverse.index k
    have hi : (ord a).index l=k := inverse_index _ _
    have e3 : corner (Lay (fi a)) k=normalize s t (corner (q a) l) := hi ▸ pl a ha l
    rw [pi f hf p hpf,pi f hf r hrf,e3,normalize_orient s t hs hG,hdir]
    unfold ξ χ
    rcases hχ with he|he <;> rw [he] <;> unfold orient projection scale2 sub2 <;> simp only [inverse_index] <;> grind
  have mem (a : Nat) (k : Fin 3) : corner (q a) k∈corners3 (q a) := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [corners3,corner]
  let S := fun z => ∃ y, Grid latticeDen y ∧ normalize s t y=z
  have h3 : TripleReserve S (sideGap x) := by
    intro a b c ha hb hc h
    exact image_side_reserve _ _ (lattice_side_reserve x) s t hs hG b a c a hb ha hc ha h
  have ends (z : Q2) (hz : z=p ∨ z=r) :
      rowGap x≤ξ*det (sub (corner (Lay (fi f)) (idx f r)) (corner (Lay (fi f)) (idx f p)))
        (sub (V (fi g) (idx g z)) (V (fi f) (idx f z))) := by
    let w : Row := ((corners3 (q f)).idxOf z,(corners3 (q g)).idxOf z,d)
    have hw : w∈R := by rw [hR]; rcases hz with rfl|rfl <;> simp [w]
    have hrw := cross_pair_row P N e f g w hf hg ha hb (by
      change w∈contactRows (classifyPair (corners3 (q f)) (corners3 (q g))); rw [hclass]; exact hw)
    have hpos' := hpositive w hw
    rcases hrows f g w hrw with hh|hh
    · have hgt : rowGap x<χ*det2 (linearNormalize s t d) (sub2 (V (fi g) (idx g z)) (V (fi f) (idx f z))) := hh.2
      rw [hdir,transported_edge_vector] at hgt
      rw [pi f hf r hrf,pi f hf p hpf]
      unfold ξ
      unfold det2 sub2 scale2 at hgt
      unfold det sub
      grind
    · have hbad := hh.1
      exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt hpos')) hbad)
  have hkl : idx g p≠idx g r := by
    intro he
    apply hne
    apply normalize_injective s t hs hG
    rw [←pi g hg p hpg,←pi g hg r hrg,he]
  apply full_edge_certificate Lay V (AdmW 4) _ _ S h3 hAU (fi f) (fi g)
    (idx f p) (idx f r) (idx g p) (idx g r) hkl ((pi g hg p hpg).trans (pi f hf p hpf).symm)
    ((pi g hg r hrg).trans (pi f hf r hrf).symm) (hccw _ (hi _ hg)).2 ξ hξ
  · intro h hh k
    have hm (a : Nat) (ha : a<1797) : S (corner (Lay (fi a)) k) := by
      rw [←unitAt_carry _ k]
      exact placed_unit_lattice _ _ _ hP _ _ _ _ _ hpos a ha _ (unitAt_mem k)
    rcases hh with rfl|rfl
    · exact hm _ hf
    · exact hm _ hg
  · intro k
    rw [side f hf]
    have := ps _ (mem f ((ord f).inverse.index k)) p hpg
    grind
  · intro k
    rw [side g hg]
    have := ps p hpf _ (mem g ((ord g).inverse.index k))
    grind
  · exact ends p (Or.inl rfl)
  · exact ends r (Or.inr rfl)

#print axioms forward_edge_certificate
end
end ConvexUnfolding.SectionK.ExteriorSAT
