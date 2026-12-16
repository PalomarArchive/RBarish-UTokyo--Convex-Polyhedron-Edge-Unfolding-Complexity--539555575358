module
public import ConvexUnfolding.Nets.Tables.ReliefSectorGap
public import ConvexUnfolding.Nets.Tables.ReliefHorizontalSector
public import ConvexUnfolding.Nets.Tables.ReliefCaseGeometry
public import ConvexUnfolding.Nets.TheoremT.ExteriorRootHorizontal

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Literal chart inputs for the horizontal source-one exception
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.ReliefWalk ConvexUnfolding.SectionC.DyadicBounds
open Lean.Grind Std ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid
open ConvexUnfolding.SectionK.ExteriorRootRows

theorem source_one_label_checked : (List.range 285).all (fun w => !(rawPoint w==rawPoint 1) || w==1)=true := by
  decide +kernel

theorem source_one_from_corner (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (g : Nat) (hg : g<561) (k : Fin 3) (hp : tableCorner P N e g k=fpPt 1) :
    sourceOne g=true := by
  let w := Labels.labelAt (F0 g) k
  have hw : w<285 := upper_label_bound g hg k
  have he := hp
  rw [←nominal_corner_table,upper_nominal_corner P N e g hg k,literal_corner P N hP g (by omega) k] at he
  have raw : rawPoint w=rawPoint 1 := (rawPoint_fp w (by omega)).trans (he.trans (rawPoint_fp 1 (by decide)).symm)
  have code := List.all_eq_true.mp source_one_label_checked w (List.mem_range.mpr hw)
  simp only [raw,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] at code
  apply List.contains_iff_mem.mpr
  exact code ▸ labelAt_mem (F0 g) k

theorem normalized_horizontal (d : Q2) (hx : d.1≠0) (hy : d.2=0) :
    normalized d=(-1,0) ∧ d=scale2 (-d.1) (-1,0) := by
  have ma : max d.1.abs d.2.abs=d.1.abs := by
    rw [hy,Rat.abs_zero,Rat.max_def]
    have hnon : 0≤d.1.abs := Rat.abs_nonneg
    split <;> grind
  have sn : normalization d= -d.1 := by
    unfold normalization
    rw [ma]
    by_cases h : d.1<0
    · have hn : 0≤ -d.1 := by grind
      simp only [h,true_or,ite_true]
      rw [←Rat.abs_neg,Rat.abs_of_nonneg hn]
    · simp only [h,hx,false_and,false_or,ite_false,Rat.abs_of_nonneg (Rat.not_lt.mp h)]
  have hi := Rat.mul_inv_cancel (-d.1) (show -d.1≠0 by grind)
  constructor
  · apply Prod.ext <;> simp only [normalized,scale2,sn,hy,Rat.div_def,Rat.one_mul,Rat.mul_zero] <;> grind
  · apply Prod.ext <;> simp only [scale2,hy] <;> grind

theorem source_one_case_inputs {P : Nat → Q2} {N : Nat} {e : W} {sheet : Nat → Fin 7}
    (hchart : ChartData P N e sheet) (hP : FootprintAt P N) (hd : decode N e=true)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (hf : f<561) (hg : g<561)
    (ha : r.1<3) (hp : tableCorner P N e f ⟨r.1,ha⟩=fpPt 1) (hy : r.2.2.2=0) :
    let a := pack (sheet f).val f r.1
    sourceOne g=true ∧ pointOf a=placedPoint 6 1 ∧ normalized r.2.2=(-1,0) ∧
      r.2.2.1≠0 ∧ r.2.2=scale2 (-r.2.2.1) (-1,0) := by
  obtain ⟨_,_,_,hb,eq,_⟩ := isRow_geometry P N e hP f g r hr
  have hq : tableCorner P N e g ⟨r.2.1,hb⟩=fpPt 1 := by
    rw [←nominal_corner_table,located_corner,←eq,←located_corner _ _ _ _ ⟨r.1,ha⟩,nominal_corner_table]
    exact hp
  obtain ⟨hx,_⟩ := horizontal_source_cases P N e hP hd f g r hf hg hr hy 1 (by decide) ⟨r.1,ha⟩ hp rfl
  obtain ⟨hn,he⟩ := normalized_horizontal r.2.2 hx hy
  refine ⟨source_one_from_corner P N e hP g hg _ hq,?_,hn,hx,he⟩
  have p := packed_point_corner hchart f (by omega) ⟨r.1,ha⟩
  rw [nominal_corner_table,hp] at p
  have hraw : placedPoint 6 1=fpPt 1 := by
    exact relative_image (6:Fin 7) 1 (by decide)
  exact p.trans hraw.symm

theorem sector_record_on_trails {P : Nat → Q2} {N : Nat} {e : W} {s : Nat → Fin 7}
    (hN : 0<N) (hd : decode N e=true) (hs : ChartLaws N e s) (g : Nat)
    (hgl : 140≤g) (hgu : g<281) (hw : sourceOne g=true) {xs ys : List Edge}
    (tx : Trail (placedAdj P N e s (s 281)) (faceId s (bridgeFace 1)) (faceId s 281) xs)
    (ty : Trail (placedAdj P N e s (s g)) (faceId s (bridgeFace 0)) (faceId s g) ys)
    (T : Nat) (hT : 1≤T) :
    let v := recordValue 6 281 1 6 g 0 (placedPoint 6 1) (-1,0) (fun i => coefficient xs i-coefficient ys i)
    let gap := radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -gap ∨ gap<v.1+v.2/(T:Rat) := by
  rw [bridge_numbers.2.1] at tx
  obtain rfl := trail_back_to_start tx
  obtain ⟨hb,hz⟩ := sector_counts_on_route hN hd hs g hgl hgu ty
  apply sector_gap g hgl hgu hw _ _ _ T hT
  · simp only [coefficient_nil,Int.zero_sub]; omega
  · intro i hi ne; rw [coefficient_nil,hz i hi ne,Int.sub_self]

#print axioms sector_record_on_trails
#print axioms source_one_case_inputs
end ConvexUnfolding.SectionK.ReliefPackets.Winding
