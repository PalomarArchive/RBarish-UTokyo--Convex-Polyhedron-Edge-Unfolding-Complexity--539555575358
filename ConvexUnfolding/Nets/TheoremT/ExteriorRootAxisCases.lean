module

public import ConvexUnfolding.Nets.TheoremT.ExteriorCandidateSupport
public import ConvexUnfolding.Nets.TheoremT.ExteriorRootPhaseRows
public import ConvexUnfolding.Nets.Tables.ReliefBaseGradients

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All upper face pairs supporting a horizontal axis at the source endpoints
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorRootRows
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionK.ExteriorSAT ConvexUnfolding.SectionK.ExteriorOverlap
open ConvexUnfolding.SectionK.ReliefPackets ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ExteriorAtlas

def upperTemplate (f : Nat) : List Q2 := (triList (lk 64 CF (0,0,0) f)).map rawPoint
def belowOne : List Nat := [140,141,144,145,146,147,148,149,150,151]

def upperRootCheck (f : Nat) : Bool :=
  let T := upperTemplate f
  [0,1].all fun z => !(T.contains (rawPoint z)) ||
    ((!(T.all (fun p => decide (0≤p.2))) || f==(if z=0 then 286 else 281)) &&
     (z != 1 || !(T.all (fun p => decide (p.2≤0))) || belowOne.contains f) &&
     (z != 0 || !([0,1,2].any (fun k => decide ((edgeDir T k).2=0))) || f==140))

set_option maxRecDepth 10000 in
theorem upper_root_checked : (List.range 561).all upperRootCheck=true := by decide +kernel

theorem upper_label_bound (f : Nat) (hf : f<561) (k : Fin 3) : Labels.labelAt (F0 f) k<285 := by
  have six : (6:Fin 7).val=6 := rfl
  have hc := face_slot (6:Fin 7) f (by omega) (by simp [six,hf]) k
  simpa only [slotValid,six,ite_true,decide_eq_true_eq] using hc

theorem upper_template_corners (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (f : Nat) (hf : f<561) : upperTemplate f=corners3 (nominalLayout P N e f) := by
  have eq (k : Fin 3) : rawPoint (Labels.labelAt (F0 f) k)=corner (nominalLayout P N e f) k := by
    rw [upper_nominal_corner P N e f hf k,literal_corner P N hP f (by omega) k,
      rawPoint_fp _ (by have := upper_label_bound f hf k; omega)]
  unfold upperTemplate
  rw [lkF]
  change [rawPoint (Labels.labelAt (F0 f) 0),rawPoint (Labels.labelAt (F0 f) 1),rawPoint (Labels.labelAt (F0 f) 2)]=_
  rw [eq,eq,eq]
  rfl

theorem root_check_meaning (T : List Q2) (f z : Nat) (hz : z<2) (hf : f<561) (hT : T=upperTemplate f)
    (hzT : fpPt z∈T) :
    ((∀ p∈T, 0≤p.2) → f=if z=0 then 286 else 281) ∧
    (z=1 → (∀ p∈T, p.2≤0) → f∈belowOne) ∧
    (z=0 → (∃ k∈[0,1,2], (edgeDir T k).2=0) → f=140) := by
  have hc := List.all_eq_true.mp upper_root_checked f (List.mem_range.mpr hf)
  have hz' : z∈[0,1] := by simp; omega
  have hh := List.all_eq_true.mp hc z hz'
  change (!(List.contains (upperTemplate f) (rawPoint z)) || _) =true at hh
  rw [←hT,rawPoint_fp z (by omega),List.contains_iff_mem.mpr hzT] at hh
  simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    beq_iff_eq,bne_iff_ne,List.contains_iff_mem] at hh
  obtain ⟨⟨ha,hb⟩,hd⟩ := hh
  refine ⟨?_,?_,?_⟩
  · intro h
    have b := List.all_eq_true.mpr (fun p hp => _root_.decide_eq_true (h p hp))
    rcases ha with h'|h'
    · rw [b] at h'; contradiction
    · exact h'
  · intro hz h
    have b := List.all_eq_true.mpr (fun p hp => _root_.decide_eq_true (h p hp))
    rcases hb with (h'|h')|h'
    · exact False.elim (h' hz)
    · rw [b] at h'; contradiction
    · exact h'
  · intro hz h
    obtain ⟨k,hk,hk'⟩ := h
    have b : [0,1,2].any (fun k => decide ((edgeDir T k).2=0))=true :=
      List.any_eq_true.mpr ⟨k,hk,_root_.decide_eq_true hk'⟩
    rcases hd with (h'|h')|h'
    · exact False.elim (h' hz)
    · rw [b] at h'; contradiction
    · exact h'

theorem horizontal_source_cases (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (f g : Nat) (r : Row) (hf : f<561) (hg : g<561) (hr : IsRow P N e f g r) (hy : r.2.2.2=0)
    (z : Nat) (hz : z<2) (a : Fin 3) (hp : tableCorner P N e f a=fpPt z) (hia : a.val=r.1) :
    r.2.2.1≠0 ∧ (if z=0 then ((f=140 ∧ g=286) ∨ (f=286 ∧ g=140))
      else ((f∈belowOne ∧ g=281) ∨ (f=281 ∧ g∈belowOne))) := by
  let A := nominalLayout P N e f
  let B := nominalLayout P N e g
  obtain ⟨_,_,hc⟩ := isRow_classifier _ _ _ _ _ _ hr
  change r∈contactRows (classifyPair (corners3 A) (corners3 B)) at hc
  obtain ⟨h1,h2,hcommon,haxis⟩ := classify_row_support _ _ _ hc
  have hA := nominal_layout_positive P N e hP hd f (by omega)
  have hB := nominal_layout_positive P N e hP hd g (by omega)
  have hn := axis_support A B hA hB _ haxis
  have hx : r.2.2.1≠0 := by
    rcases hn.1 with h|h
    · exact False.elim (h (by rw [hy]; decide))
    · exact h
  refine ⟨hx,?_⟩
  have he : (corners3 A).getD r.1 (0,0)=fpPt z := by
    rw [←hia,←hp,←nominal_corner_table]
    rcases SectionI.Fib.CP.fin3 a with rfl|rfl|rfl <;> rfl
  have mem (l : List Q2) (i : Nat) (hi : i<l.length) : l.getD i (0,0)∈l := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]; exact List.getElem_mem hi
  have hpa : fpPt z∈corners3 A := he ▸ mem _ _ h1
  have hpb : fpPt z∈corners3 B := (hcommon.symm.trans he) ▸ mem _ _ h2
  have hya : (fpPt z).2=0 := by rcases (show z=0 ∨ z=1 by omega) with rfl|rfl <;> decide +kernel
  have sep (x : Q2) (h : x∈corners3 A) (y : Q2) (h' : y∈corners3 B) : r.2.2.1*x.2≤r.2.2.1*y.2 := by
    have hh := hn.2 x h y h'
    simp only [projection,hy,Rat.neg_zero,Rat.zero_mul,Rat.zero_add] at hh
    exact hh
  have sp : ((∀w∈corners3 A,w.2≤0) ∧ (∀w∈corners3 B,0≤w.2)) ∨
      ((∀w∈corners3 B,w.2≤0) ∧ (∀w∈corners3 A,0≤w.2)) := by
    by_cases pos : 0<r.2.2.1
    · apply Or.inl; constructor
      · intro w hw; apply Rat.le_of_mul_le_mul_left (c:=r.2.2.1) _ pos; simpa only [hya] using sep w hw _ hpb
      · intro w hw; apply Rat.le_of_mul_le_mul_left (c:=r.2.2.1) _ pos; simpa only [hya] using sep _ hpa w hw
    · have hpos : 0< -r.2.2.1 := by grind
      apply Or.inr; constructor
      · intro w hw; apply Rat.le_of_mul_le_mul_left (c:= -r.2.2.1) _ hpos
        have hh := sep _ hpa w hw; rw [hya] at hh; grind
      · intro w hw; apply Rat.le_of_mul_le_mul_left (c:= -r.2.2.1) _ hpos
        have hh := sep w hw _ hpb; rw [hya] at hh; grind
  have hca := root_check_meaning _ f z hz hf (upper_template_corners P N e hP f hf).symm hpa
  have hcb := root_check_meaning _ g z hz hg (upper_template_corners P N e hP g hg).symm hpb
  by_cases hz0 : z=0
  · rw [if_pos hz0]
    have hx' : (∃k∈[0,1,2], (edgeDir (corners3 A) k).2=0) ∨ (∃k∈[0,1,2], (edgeDir (corners3 B) k).2=0) := by
      obtain ⟨c,hm,he⟩ := List.mem_map.mp haxis
      obtain ⟨hl,hl',hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp hm).1
      obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨sg,hsg,eq⟩ := List.mem_map.mp hm
      have hy' := congrArg Prod.snd he
      rw [←eq] at hy'
      change sg*(edgeDir hl k).2=r.2.2.2 at hy'
      rw [hy] at hy'
      have hh : (edgeDir hl k).2=0 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hsg
        rcases hsg with rfl|rfl <;> grind
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl'
      rcases hl' with rfl|rfl
      · exact Or.inl ⟨k,hk,hh⟩
      · exact Or.inr ⟨k,hk,hh⟩
    have is140 := hx'.imp (hca.2.2 hz0) (hcb.2.2 hz0)
    have is286 := sp.elim (fun h => Or.inr (hcb.1 h.2)) (fun h => Or.inl (hca.1 h.2))
    rw [if_pos hz0] at is286
    omega
  · rw [if_neg hz0]
    have hz1 : z=1 := by omega
    have ca := hca.1
    have cb := hcb.1
    rw [if_neg hz0] at ca cb
    exact sp.elim (fun h => Or.inl ⟨hca.2.1 hz1 h.1,cb h.2⟩) (fun h => Or.inr ⟨ca h.2,hcb.2.1 hz1 h.1⟩)

#print axioms horizontal_source_cases
end ConvexUnfolding.SectionK.ExteriorRootRows
