module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineStarData
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineRanks
public import ConvexUnfolding.Nets.Tables.ReliefBaseGradients
public import ConvexUnfolding.Nets.Tables.ReliefPacketContacts
public import ConvexUnfolding.Nets.Tables.ReliefTinyCorrection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The support, slope and common-corner values of a baseline hat
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.RationalTreeDevelopment

theorem raw_hat_slope (i : Fin 3) (q : Nat) (hq : q<1797) :
    Box (gradient rawPoint (rawHat i) (F0 q)) (2^144) := by
  by_cases hh : hasHat i (F0 q)=true
  · obtain ⟨n,rfl⟩ := hat_range i q i.isLt hq hh
    have h := hat_sizes i n
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  · simp only [hasHat,decide_eq_true_eq,not_or] at hh
    have eq : gradient rawPoint (rawHat i) (F0 q)=(0,0) := by
      simp only [gradient,rawHat,ite_eq_right hh.1,ite_eq_right hh.2.1,ite_eq_right hh.2.2,Rat.sub_self,Rat.zero_mul,
        Rat.mul_zero,Rat.div_def,Rat.zero_mul]
    rw [eq]
    exact box_zero _ (by decide +kernel)

theorem hat_equal_at_corner (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797) (a b : Fin 3)
    (eq : tableCorner P N e f a=tableCorner P N e g b) (i : Fin 3) :
    nominalHeight P (templateLift N (rawHat i)) N e f a=
      nominalHeight P (templateLift N (rawHat i)) N e g b := by
  obtain ⟨s,_,_,hs⟩ := table_corner_rank P N e hP hd f hf
  obtain ⟨t,_,_,ht⟩ := table_corner_rank P N e hP hd g hg
  obtain ⟨ha,hfa,hea⟩ := hs a
  obtain ⟨hb,hgb,heb⟩ := ht b
  have hr := equal_ranks _ _ hfa hgb (hea.symm.trans (eq.trans heb))
  have hcode := (BaselineRanks.rank_tag s.val _ s.isLt (slot_label_bound ha) hfa).trans
    ((congrArg (fun u => BaselineRanks.tag (representative u%901)) hr).trans
      (BaselineRanks.rank_tag t.val _ t.isLt (slot_label_bound hb) hgb).symm)
  have same (w : Nat) : rawHat i (BaselineRanks.tag w)=rawHat i w := by
    rcases Fib.CP.fin3 i with rfl|rfl|rfl <;> unfold rawHat BaselineRanks.tag <;> split <;> rename_i h <;>
      first | rfl | (simp only [not_or] at h; simp [hatLabel,h])
  rw [nominal_height_template _ _ _ _ _ hf,nominal_height_template _ _ _ _ _ hg,templateLift_shift,
    templateLift_shift,←same (Labels.labelAt (F0 f) a),←same (Labels.labelAt (F0 g) b),hcode]

def beforeHat (i : Fin 3) (b : Nat → Rat) (w : Nat) := coarseRaw w+
  (if 0<i.val then b 0*rawHat 0 w else 0)+(if 1<i.val then b 1*rawHat 1 w else 0)

theorem hat_strain (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (i : Fin 3)
    (coeff : Nat → Rat) (q : Nat) (hq : q<1797) (a b : Fin 3) :
    let t := nominalLayout P N e q
    let v := starGradient i
    let A := nominalHeight P (templateLift N (beforeHat i coeff)) N e q
    let B := nominalHeight P (templateLift N (rawHat i)) N e q
    dot2 (sub2 (corner t b) (corner t a)) (sub2 (scale2 (B b) v) (scale2 (B a) v))=
      (A b-A a)*(B b-B a) := by
  intro t v A B
  let w := Labels.labelAt (F0 q)
  have hk (K : Nat → Rat) (k : Fin 3) : nominalHeight P (templateLift N K) N e q k=K (w k) :=
    (nominal_height_template _ _ _ _ _ hq k).trans (templateLift_shift _ _ _)
  by_cases hh : hasHat i (F0 q)=true
  · obtain ⟨n,hn⟩ := hat_range i q i.isLt hq hh
    have hupper : q<561 := by rcases Fib.CP.fin3 i with rfl|rfl|rfl <;> simp [starStart] at hn <;> omega
    have pt (k : Fin 3) : corner t k=rawPoint (w k) := by
      rw [upper_nominal_corner _ _ _ _ hupper,X1H.extFaces_getD _ _ hq,labelAt_shift,hP _ (by have := upper_small q hupper k; omega),
        rawPoint_fp (w k) (Nat.lt_trans (upper_small q hupper k) (by decide))]
    have dat (u z : Fin 3) := star_data i n u z
    have val (k : Fin 3) : A k=coarseRaw (w k) := by
      have dd := (dat k k).2
      rw [←hn] at dd
      rw [show A k=beforeHat i coeff (w k) from hk _ k]
      rcases Fib.CP.fin3 i with rfl|rfl|rfl
      · change coarseRaw (w k)+0+0=_
        rw [Rat.add_zero,Rat.add_zero]
      · have d0 : rawHat 0 (w k)=0 := dd 0 (by decide)
        change coarseRaw (w k)+coeff 0*rawHat 0 (w k)+0=_
        rw [d0,Rat.mul_zero,Rat.add_zero,Rat.add_zero]
      · have d0 : rawHat 0 (w k)=0 := dd 0 (by decide)
        have d1 : rawHat 1 (w k)=0 := dd 1 (by decide)
        change coarseRaw (w k)+coeff 0*rawHat 0 (w k)+coeff 1*rawHat 1 (w k)=_
        rw [d0,d1,Rat.mul_zero,Rat.mul_zero,Rat.add_zero,Rat.add_zero]
    have dh := (dat a b).1
    rw [←hn] at dh
    rw [pt b,pt a,val a,val b]
    change coarseRaw (w b)-coarseRaw (w a)=dot2 v (sub2 (rawPoint (w b)) (rawPoint (w a))) at dh
    rw [dh]
    simp only [dot2,sub2,scale2]
    grind
  · simp only [hasHat,decide_eq_true_eq,not_or] at hh
    have hz (k : Fin 3) : B k=0 := by
      rw [show B k=rawHat i (w k) from hk _ k]
      rcases Fib.CP.fin3 k with rfl|rfl|rfl
      · exact ite_eq_right hh.1
      · exact ite_eq_right hh.2.1
      · exact ite_eq_right hh.2.2
    rw [hz a,hz b]
    simp only [scale2,sub2,dot2,Rat.zero_mul,Rat.sub_self,Rat.mul_zero,Rat.add_zero]

#print axioms hat_strain
#print axioms hat_equal_at_corner
end ConvexUnfolding.SectionK.ReliefPackets
