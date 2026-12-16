module
public import ConvexUnfolding.Nets.Tables.ReliefContactCaseMap
public import ConvexUnfolding.Nets.Tables.ReliefTinyActualError
public import ConvexUnfolding.Nets.Tables.ReliefSectorContact
public import ConvexUnfolding.Nets.Tables.ReliefWindingEmitted
public import ConvexUnfolding.Nets.Tables.ReliefWindingNormalizedAxis
public import ConvexUnfolding.Nets.TheoremT.ExteriorRootHorizontal

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A nonzero constant for every emitted polynomial

A fixed chart certificate separates the coarse model by more than the two
rounding errors. The root comparison and the one-generator sector cover
the horizontal contacts at the first two source vertices.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ReliefWalk

set_option maxRecDepth 18000

def EntryGaps : Prop := ∀ i, i<caseCount → ∀ n : Nat → Int, ∀ T : Nat, 1≤T →
  (∀ j∈termsOn (sheetOf (entryA i)) (sheetOf (entryB i)),
    -((turnBound[j]?.getD 0:Nat):Int)≤n j ∧ n j≤((turnBound[j]?.getD 0:Nat):Int)) →
  let v := contactRecordValue (entryA i) (entryB i) (entryE i) (entryC i) n
  let t := radius 900/(T:Rat)
  v.1+v.2/(T:Rat)< -t ∨ t<v.1+v.2/(T:Rat)

private theorem packed_valid {P N e s} (hs : ChartData P N e s) (q k : Nat) (hq : q<1797) (hk : k<3) :
    pack (s q) q k<37737 ∧ validFace (pack (s q) q k)=true := by
  have ht := (s q).isLt
  obtain ⟨j,f,_⟩ := unpack (s q) q k hq hk
  refine ⟨by unfold pack; omega,?_⟩
  simp only [validFace,j,f,decide_eq_true_eq]
  have hc := (hs q hq).1
  by_cases hh : q<561
  · exact Or.inl ⟨hc.mpr hh,hh⟩
  · exact Or.inr ⟨by omega,by omega,hq⟩

private theorem trail_port_281 {P N e s j c xs} (hN : 0<N) (hd : decode N e=true) (hc : c<3)
    (t : Trail (placedAdj P N e s j) (faceId s (bridgeFace c)) (faceId s 281) xs) : c=1 := by
  have hroot : bridgeFace c<1797 := Nat.lt_trans (port_faces_upper c hc) (by decide)
  have path : Reach (ModelAdj P N e) (bridgeFace c) 281 := by
    simpa only [faceId_mod s _ hroot,faceId_mod s 281 (by decide)] using trail_model t
  have hr := (packed_root_compatible hN hd 6 281 0 c (by decide) (by decide) hc path).1
  have h := List.all_eq_true.mp hr 1 (by decide)
  change (false || (c==1))=true at h
  exact beq_iff_eq.mp h

theorem emitted_constant (entry_gaps : EntryGaps) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (e : W) (hd : decode (srcN x) e=true)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    (compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r).constant≠0 := by
  let P := refP o
  let N := srcN x
  let T := srcT x
  have hN := Val.srcN_pos x src hx
  have hT := Programs.srcT_pos hx
  have hP := footprintVtab x src hx o ho
  obtain ⟨s,hs⟩ := coherent_charts P N e hP hd
  change ChartData P N e s at hs
  obtain ⟨hf,hg,ha,hb,_,_⟩ := isRow_geometry P N e hP f g r hr
  let a := pack (s f) f r.1
  let b := pack (s g) g r.2.1
  obtain ⟨c,xs,ys,side,k,z,hc,tx,ty,bounds,rank,hk,hnz,dir,cases_,herr⟩ :=
    emitted_winding_record hN hP hd hs f g r hr T hT
  let axis := normalized (caseAxis a b side k)
  let v := recordValue (s f) f c (s g) g 0 (pointOf a) axis (difference xs ys)
  let R := fun H => rowValue P H nuC circumC N e f g (scaleRow z r)
  let Y := R (templateLift N (selectedCoarse T))
  have hbox : Box (scale2 z r.2.2) 1 := dir ▸ normalized_box _
  have htiny := Tiny.actual_tiny_error x src hx o ho P e hN hP hd f g r hr z hbox
  intro hzero
  have eval0 : R (heightsAt (refH o) reliefZero)=z*0 := by
    change rowValue P _ _ _ _ _ _ _ (scaleRow z r)=_
    rw [scale_row_value]; exact congrArg (z*·) hzero
  have htpos : 0<1/(T:Rat) := inverse_positive _ (by exact_mod_cast (show 0<T by omega))
  apply Tiny.constant_nonzero_of_record _ Y (v.1+v.2/(T:Rat)) z (1/(T:Rat)) htpos herr htiny _ eval0
  rw [show radius 900*(1/(T:Rat))=radius 900/(T:Rat) by simp only [Rat.div_def,Rat.one_mul]]
  rcases cases_ with hcase|hroot
  · obtain ⟨wa,va⟩ := packed_valid hs f r.1 hf ha
    obtain ⟨wb,vb⟩ := packed_valid hs g r.2.1 hg hb
    obtain ⟨i,hi,ea,eb,rep⟩ := case_representation a b side k c hk hc wa wb va vb rank hcase
    have bound : ∀ j∈termsOn (sheetOf (entryA i)) (sheetOf (entryB i)),
        -((turnBound[j]?.getD 0:Nat):Int)≤difference xs ys j ∧
          difference xs ys j≤((turnBound[j]?.getD 0:Nat):Int) := by
      intro j hj
      exact bounds j (List.mem_range.mp (List.mem_filter.mp hj).1)
    have separated := entry_gaps i hi (difference xs ys) T hT bound
    obtain ⟨sa,fa,_⟩ := unpack (s f) f r.1 hf ha
    obtain ⟨sb,fb,_⟩ := unpack (s g) g r.2.1 hg hb
    change sheetOf a=(s f).val at sa
    change sheetOf b=(s g).val at sb
    change faceOf a=f at fa
    change faceOf b=g at fb
    have re := rep (difference xs ys)
    rw [sa,sb,fa,fb] at re
    change v=_ at re
    simpa only [re] using separated
  · obtain ⟨hu,hv,hy,w,hw,hw2,hpos⟩ := hroot
    rcases ExteriorRootRows.source_horizontal_constant_or_sector x src hx o ho e hd f g r hu hv hr hy w hw2 hw hpos with correct|sector
    · exact False.elim (correct hzero)
    · obtain ⟨rfl,rfl,low,high,_⟩ := sector
      have cc := trail_port_281 hN hd (show c<3 by omega) tx
      subst c
      obtain ⟨isOne,point,orient,_,_⟩ := source_one_case_inputs hs hP hd 281 g r hr hu hv hw hpos hy
      have chart : ChartLaws N e s := fun f hf => ⟨(hs f hf).1,(hs f hf).2.1⟩
      have pass := sector_record_on_trails hN hd chart g (by omega) high isOne tx ty T hT
      have exactAxis := (normalized_case_axis r.2.2 (caseAxis a b side k) z hnz dir).trans orient
      have sA := (hs 281 hf).1.mpr hu
      have sB := (hs g hg).1.mpr hv
      change pointOf a=placedPoint 6 1 at point
      have diff : difference xs ys=(fun i => coefficient xs i-coefficient ys i) := funext (fun _ => rfl)
      simpa only [v,axis,point,exactAxis,sA,sB,diff] using pass

theorem noZero_of_entry_gaps (h : EntryGaps) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) : NoZeroRow x := by
  intro o ho e _ hd _ f g r hr
  exact Or.inl (emitted_constant h x src hx o ho e hd f g r hr)

#print axioms noZero_of_entry_gaps
end ConvexUnfolding.SectionK.ReliefPackets.Winding
