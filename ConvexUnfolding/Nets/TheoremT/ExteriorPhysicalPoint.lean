module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalContact
public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalDisjoint
public import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeCertificate
public import ConvexUnfolding.Nets.TheoremT.ExteriorIncidentCertificate
public import ConvexUnfolding.Nets.TheoremT.ExteriorContactFrames

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A literal accepted singleton contact gives a certificate in the developed tree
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

open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.Restrict ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionC.DyadicBounds

theorem normalized_direction_support (s t A B L M : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (oA oB : Order) (hA : ∀ k : Fin 3, corner L (oA.index k)=normalize s t (corner A k))
    (hB : ∀ k : Fin 3, corner M (oB.index k)=normalize s t (corner B k)) (d : Q2) (hd : SupportsDir A B d) :
    SupportsDir L M (scale2 (orient t.a t.b t.c/orient s.a s.b s.c) (linearNormalize s t d)) := by
  intro u hu v hv
  obtain ⟨a,ha,rfl⟩ := (placed_membership s t A L oA hA _).mp hu
  obtain ⟨b,hb,rfl⟩ := (placed_membership s t B M oB hB _).mp hv
  have hown := hd a ha b hb
  have he := pullVector_det s t hs hg (linearNormalize s t d) (linearNormalize s t (sub b a))
  rw [pullVector_linearNormalize s t hs hg,pullVector_linearNormalize s t hs hg] at he
  have hdiff : sub (normalize s t b) (normalize s t a)=linearNormalize s t (sub b a) :=
    normalize_difference s t b a
  change 0≤det2 _ (sub (normalize s t b) (normalize s t a))
  rw [hdiff]
  have eq : det2 (scale2 (orient t.a t.b t.c/orient s.a s.b s.c) (linearNormalize s t d))
      (linearNormalize s t (sub b a))=det2 d (sub b a) := by
    change det2 d (sub b a)=(orient t.a t.b t.c/orient s.a s.b s.c)*det2 (linearNormalize s t d)
      (linearNormalize s t (sub b a)) at he
    rw [he]
    simp only [det2,scale2]; grind
  rw [eq]
  exact hown

theorem actual_row_reserve_pos (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) : 0<rowGap x := by
  have hn : 0<(srcN x : Rat) := Rat.natCast_pos.mpr (Val.srcN_pos x src hx)
  have ht : 0<(srcT x : Rat) := Rat.natCast_pos.mpr (by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx)
  have hTT := Rat.mul_pos ht ht
  have hNTT := Rat.mul_pos hn hTT
  have inv (a : Rat) (h : 0<a) : 0<1/a := by rw [Rat.div_def,Rat.one_mul]; exact Rat.inv_pos.mpr h
  have minpos (a b : Rat) (h : 0<a) (h' : 0<b) : 0<min a b := by rw [Rat.min_def]; split <;> assumption
  unfold rowGap FwdN.muStar
  exact minpos _ _ (inv _ (power_pos _)) (minpos _ _ (inv _ (Rat.mul_pos (power_pos _) hNTT))
    (inv _ (Rat.mul_pos (power_pos _) hTT)))

set_option maxRecDepth 4096 in
theorem forward_point_certificate (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hx1 : Ext.x1 coeffHeight x e=true)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f g : Nat) (hf : f<1797) (hg : g<1797)
    (ha : inBOf (srcN x) e f=false) (hb : inBOf (srcN x) e g=true) (R : List Row)
    (hclass : classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g)=.point R) :
    let fi := exteriorTreeFace x (FwdC.fwd (Labels.mesh x) x e σ β)
    CertAny Lay V (AdmW 4) (fi f) (fi g) (sideGap x) (rowGap x) ∨
    CertAny Lay V (AdmW 4) (fi g) (fi f) (sideGap x) (rowGap x) := by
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
  obtain ⟨_,r,hrmem,hnum⟩ := (accepted_point_iff _ _).mp hacc
  change classifyPair (corners3 (q f)) (corners3 (q g))=.point R at hclass
  obtain ⟨p,hpf,hpg,hvs,hR⟩ := point_contact_shape _ _ R hclass
  let idx := fun a => (ord a).index (rowCorner ((corners3 (q a)).idxOf p))
  have pl (a : Nat) (ha : a<1797) (k : Fin 3) :
      corner (Lay (fi a)) ((ord a).index k)=normalize s t (corner (q a) k) := by
    rw [nominal_corner_table]; exact hpos a ha k
  have atp (a : Nat) (ha : a<1797) (hp : p∈corners3 (q a)) : corner (Lay (fi a)) (idx a)=normalize s t p :=
    (pl a ha _).trans (congrArg _ (located_index _ _ hp))
  let χ := orient t.a t.b t.c/orient s.a s.b s.c
  let U := sub2 (V (fi g) (idx g)) (V (fi f) (idx f))
  let contact : Q2 → Row := fun d => ((corners3 (q f)).idxOf p,(corners3 (q g)).idxOf p,d)
  have signs (v : Q2) (hv : v∈axisDirections (corners3 (q f)) (corners3 (q g))) :
      (0<rowValue P (refH o) nuC circumC N e f g (contact v) ∧ rowGap x<χ*det2 (linearNormalize s t v) U) ∨
      (rowValue P (refH o) nuC circumC N e f g (contact v)<0 ∧ χ*det2 (linearNormalize s t v) U< -rowGap x) := by
    apply hrows f g (contact v)
    apply cross_pair_row P N e f g _ hf hg ha hb
    change contact v∈contactRows (classifyPair (corners3 (q f)) (corners3 (q g)))
    rw [hclass]
    change contact v∈R
    rw [hR]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  rw [hR] at hrmem
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hrmem
  change contact d=r at he
  rw [←he] at hnum
  have hμ := actual_row_reserve_pos x src hx
  have dpos : 0<det2 (scale2 χ (linearNormalize s t d)) U := by
    rcases signs d hd with hh|hh
    · have hval := hh.2
      simp only [det2,scale2] at hval ⊢; grind
    · have hb' := hh.1
      exact False.elim ((Rat.not_lt.mpr (Rat.le_of_lt hnum)) hb')
  have hdir := normalized_direction_support s t (q f) (q g) (Lay (fi f)) (Lay (fi g)) hs hG (ord f) (ord g)
    (pl _ hf) (pl _ hg) d ((supports_dir_iff _ _ _).mpr (axis_support _ _ (hct _ hf) (hct _ hg) _ hd).2)
  have hmargin : PositiveMargins (Lay (fi f)) (Lay (fi g)) U (rowGap x) := by
    intro b hvec hsupp hpos'
    obtain ⟨v,hv,he⟩ := transport_tight_axis s t (q f) (q g) _ _ hs hG (ord f) (ord g)
      (pl _ hf) (pl _ hg) p ⟨hpf,hpg⟩ b hvec hsupp
    have eq : χ*det2 (linearNormalize s t v) U=det2 b U := he U
    rcases signs v hv with hh|hh
    · exact Rat.le_of_lt (eq ▸ hh.2)
    · have hh' := hh.2
      rw [eq] at hh'; grind
  have hsingle := classified_only_point _ _ (hct _ hf) (hct _ hg) p hvs
  have lift (a : Nat) (ha : a<1797) (u : Q2) (hu : TriangleSemantics.Closed (Lay (fi a)) (normalize s t u)) : TriangleSemantics.Closed (q a) u := by
    have hcl := (closed_permute (ord a) _ _).mpr hu
    rw [ordered_placed_shape _ _ _ _ _ _ _ _ hpos a ha] at hcl
    obtain ⟨w,hw,he⟩ := (closed_map _ (normalize_combination s t) (q a) _).mp hcl
    exact normalize_injective s t hs hG _ _ he ▸ hw
  have hphysical : OnlyPoint (Lay (fi f)) (Lay (fi g)) (normalize s t p) := by
    constructor
    · intro z hz hc
      obtain ⟨a,ha,rfl⟩ := (placed_membership s t (q f) _ (ord f) (pl _ hf) z).mp hz
      exact congrArg (normalize s t) (hsingle.1 a ha (lift _ hg a hc))
    · intro z hz hc
      obtain ⟨b,hb,rfl⟩ := (placed_membership s t (q g) _ (ord g) (pl _ hg) z).mp hz
      exact congrArg (normalize s t) (hsingle.2 b hb (lift _ hf b hc))
  let S := fun z => ∃ y, Grid latticeDen y ∧ normalize s t y=z
  have h3 : TripleReserve S (sideGap x) := by
    intro a b c ha hb hc h
    exact image_side_reserve _ _ (lattice_side_reserve x) s t hs hG b a c a hb ha hc ha h
  have grid (a : Nat) (ha : a<1797) (k : Fin 3) : S (corner (Lay (fi a)) k) := by
    rw [←unitAt_carry _ k]
    exact placed_unit_lattice _ _ _ hP _ _ _ _ _ hpos a ha _ (unitAt_mem k)
  exact point_positive_cert Lay V (fi f) (fi g) _ _ S h3 (AdmW 4) hAU (grid _ hf) (grid _ hg)
    (hccw _ (hi _ hf)).2 (hccw _ (hi _ hg)).2 (idx f) (idx g) (normalize s t p) _
    (atp _ hf hpf) (atp _ hg hpg) hdir dpos hphysical hmargin

#print axioms forward_point_certificate
end
end ConvexUnfolding.SectionK.ExteriorSAT
