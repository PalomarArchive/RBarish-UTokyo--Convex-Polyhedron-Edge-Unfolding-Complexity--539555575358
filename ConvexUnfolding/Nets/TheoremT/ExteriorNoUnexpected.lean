module

public import ConvexUnfolding.Nets.TheoremT.ExteriorCandidateSupport
public import ConvexUnfolding.Nets.TheoremT.ExteriorBoundaryMeeting
public import ConvexUnfolding.Nets.TheoremT.ExteriorCommonList

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Completeness of the flat point/edge classifier under open-edge exclusion
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ.TheoremT.SourcePhase

theorem regular_classifier (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (hS : NoProperVertex s t) (hT : NoProperVertex t s) :
    classifyPair (corners3 s) (corners3 t)≠.unexpected := by
  intro hbad
  obtain ⟨haxes,⟨d,hd⟩⟩ := unexpected_axis s t hbad
  obtain ⟨hn,h⟩ := axis_support s t hs ht d hd
  obtain ⟨p,hp,hq⟩ := closed_point_of_no_strict_separator s t hs ht
    (no_separator_candidates s t hs ht haxes)
  obtain ⟨z,hzs,hzt⟩ := supported_closed_meeting s t hs ht _ _ hn h hS hT p hp hq
  let V := interVerts (corners3 s) (corners3 t)
  let C := pairCommon (corners3 s) (corners3 t)
  have full (w : Q2) : w∈V ↔ w∈corners3 s ∧ w∈corners3 t :=
    intersection_vertices_common s t hs ht _ _ hn h hS hT w
  have cfull (w : Q2) : w∈C ↔ w∈corners3 s ∧ w∈corners3 t := by
    simp only [C,pairCommon,List.mem_eraseDups,List.mem_filter,List.contains_iff_mem]
  have vnd : V.Nodup := dedup_nodup _
  have cnd : C.Nodup := dedup_nodup _
  have heqlen : V.length=C.length :=
    ((List.perm_ext_iff_of_nodup vnd cnd).mpr (fun w => (full w).trans (cfull w).symm)).length_eq
  have hnon : V≠[] := fun he => List.not_mem_nil (he ▸ (full z).mpr ⟨hzs,hzt⟩)
  have hpos : 0<V.length := List.length_pos_of_mem ((full z).mpr ⟨hzs,hzt⟩)
  have hmax := common_length_bound s t C cnd (fun x hx => (cfull x).mp hx) (missing_common_corner s t hs _ _ hn h)
  have common (w : Q2) (hw : w∈V) : C.contains w=true := List.contains_iff_mem.mpr ((cfull w).mpr ((full w).mp hw))
  have head : V.headD (0,0)∈V := by cases he : V with
                                    | nil => contradiction
                                    | cons a l => simp
  obtain ⟨hmin,hmax'⟩ := extrema_in_list V hnon
  have eqproj (a b : Q2) (ha : a∈V) (hb : b∈V) :
      projection (-d.2) d.1 a=projection (-d.2) d.1 b :=
    supported_common_projection s t _ _ h a b ((full a).mp ha) ((full b).mp hb)
  have hcol : V.all (fun w => decide (det2 (sub2 (maxQ2 V) (minQ2 V)) (sub2 w (minQ2 V))=0))=true :=
    List.all_eq_true.mpr (fun w hw => decide_eq_true
      (projection_parallel _ _ hn _ _ _ _ (eqproj _ _ hmin hmax') (eqproj _ _ hmin hw)))
  have hpar : det2 d (sub2 (maxQ2 V) (minQ2 V))=0 := by
    have he := eqproj _ _ hmin hmax'
    unfold projection at he
    unfold det2 sub2
    grind
  have hex : ∃ q∈axisDirections (corners3 s) (corners3 t), decide (det2 q (sub2 (maxQ2 V) (minQ2 V))=0)=true :=
    ⟨d,hd,decide_eq_true hpar⟩
  unfold classifyPair at hbad
  dsimp only at hbad
  split at hbad
  · cases hbad
  · split at hbad
    · cases hbad
    · split at hbad
      · cases hbad
      · split at hbad
        next h1 =>
          have hm := common _ head
          change (if C.contains (V.headD (0,0)) then _ else _)=_ at hbad
          rw [hm] at hbad; cases hbad
        next h1 =>
          have hne1 : V.length≠1 := h1
          have htwo : 2≤V.length := by omega
          have htwo' : C.length=2 := by omega
          have hm := common _ hmin
          have hr := common _ hmax'
          split at hbad
          next =>
            split at hbad
            next =>
              split at hbad
              · cases hbad
              next hNone =>
                have hNone' : (axisDirections (corners3 s) (corners3 t)).find?
                    (fun q => decide (det2 q (sub2 (maxQ2 V) (minQ2 V))=0))=none := hNone
                obtain ⟨q,hq,hq'⟩ := hex
                have hq'' := List.find?_eq_none.mp hNone' q hq
                simp_all
            next hfalse =>
              exact hfalse ⟨htwo',hm,hr,hcol⟩
          next hlt => exact hlt htwo

#print axioms regular_classifier
end ConvexUnfolding.SectionK.ExteriorSAT
