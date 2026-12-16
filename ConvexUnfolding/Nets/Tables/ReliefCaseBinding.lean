module
public import ConvexUnfolding.Nets.Tables.ReliefCaseRoots
public import ConvexUnfolding.Nets.Tables.ReliefCaseSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Semantic coverage of the finite contact records
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionJ.Registered
open Lean.Grind Std ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 6000 in
theorem emitted_case {P : Nat → Q2} {N : Nat} {e : W} {sheet : Nat → Fin 7}
    (hchart : ChartData P N e sheet) (hP : FootprintAt P N) (hN : 0<N) (hd : decode N e=true)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (c d : Nat) (hc : c<3) (hd' : d<3)
    (pc : Reach (ModelAdj P N e) (bridgeFace c) f) (pd : Reach (ModelAdj P N e) (bridgeFace d) g) :
    let a := pack (sheet f).val f r.1
    let b := pack (sheet g).val g r.2.1
    (c=1 ∨ c=2) ∧ d=0 ∧ rankOf a=rankOf b ∧ ∃ (o : Bool) (k : Nat) (t : Rat),
      k<3 ∧ t≠0 ∧ r.2.2=scale2 t (normalized (caseAxis a b o k)) ∧
      (caseValid a b o k c 0=true ∨
        (f<561 ∧ g<561 ∧ r.2.2.2=0 ∧ ∃ (z : Nat) (hz : r.1<3), z<2 ∧ tableCorner P N e f ⟨r.1,hz⟩=fpPt z)) := by
  let a := pack (sheet f).val f r.1
  let b := pack (sheet g).val g r.2.1
  obtain ⟨hf,hg,ha,hb,_,_⟩ := isRow_geometry P N e hP f g r hr
  obtain ⟨hc',rfl,af,bf⟩ := emitted_root_ports hN hd f g r hr c d hc hd' pc pd
  obtain ⟨rank,o,k,hk,orient,support,t,ht,scale⟩ := row_chart_support hchart hP hd f g r hr
  refine ⟨hc',rfl,rank,o,k,t,hk,ht,scale,?_⟩
  obtain ⟨sa,fa,ia⟩ := unpack (sheet f).val f r.1 hf ha
  obtain ⟨sb,fb,ib⟩ := unpack (sheet g).val g r.2.1 hg hb
  change sheetOf a=(sheet f).val at sa
  change faceOf a=f at fa
  change cornerOf a=r.1 at ia
  change sheetOf b=(sheet g).val at sb
  change faceOf b=g at fb
  let u := caseAxis a b o k
  by_cases hh : horizontalSource a b u=true
  · right
    simp only [horizontalSource,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,sa,sb,fa,ia] at hh
    obtain ⟨⟨⟨su,sv⟩,hz⟩,hy⟩ := hh
    refine ⟨(hchart f hf).1.mp su,(hchart g hg).1.mp sv,?_,label f r.1,ha,hz,?_⟩
    · change r.2.2=u ∨ r.2.2=scale2 (-1) u at orient
      rcases orient with h|h <;> rw [h] <;> simp only [scale2,hy,Rat.mul_zero]
    · rw [(hchart f hf).2.2 ⟨r.1,ha⟩,su]
      rfl
  · left
    have neq : a/3≠b/3 := by
      intro h
      have ff : faceOf a=faceOf b := congrArg (fun n : Nat => n%1797) h
      rw [fa,fb] at ff
      rw [ff,bf] at af; contradiction
    have sheet_ok : ((sheetOf a==6) || !(sheetOf a==sheetOf b))=true := by
      rw [sa,sb]
      by_cases s : (sheet f).val=6
      · simp [s]
      · have ne : (sheet f).val≠(sheet g).val := by
          intro eq
          have lf : (sheet f).val<6 := by have := (sheet f).isLt; omega
          have lg : (sheet g).val<6 := by omega
          have hlg : OnLowerSheet N e g (sheet f).val := by rw [eq]; exact (hchart g hg).2.1 lg
          have hs := same_lower_sheet_assembly N e hd f g (sheet f).val hf hg ((hchart f hf).2.1 lf) hlg
          rw [af,bf] at hs; contradiction
        simp [ne]
    have rc : rootCompatible a c=true := (packed_root_compatible hN hd (sheet f).val f r.1 c hf ha hc pc).1
    have rd : rootCompatible b 0=true := (packed_root_compatible hN hd (sheet g).val g r.2.1 0 hg hb hd' pd).1
    have he : (a/3==b/3)=false := beq_eq_false_iff_ne.mpr neq
    change (!(a/3==b/3) && ((sheetOf a==6) || !(sheetOf a==sheetOf b)) &&
      rootCompatible a c && rootCompatible b 0 && supportsAt a b (pointOf a) u && !(horizontalSource a b u))=true
    change supportsAt a b (pointOf a) u=true at support
    simp only [he,Bool.not_false,sheet_ok,rc,rd,support,Bool.true_and,Bool.not_eq_true']
    cases h : horizontalSource a b u <;> simp_all

#print axioms emitted_case
end ConvexUnfolding.SectionK.ReliefPackets.Winding
