module
public import ConvexUnfolding.Nets.Tables.ReliefTinyStars
public import ConvexUnfolding.Nets.Tables.ReliefChartGradient
public import ConvexUnfolding.Nets.Tables.ReliefPacketContacts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common displacement for the tiny height times the old gradient

Every nonzero tiny height is interior to a single affine region of the
bare old height. All baseline hats vanish on that region. The product of
the tiny height and this region's rotated gradient therefore agrees at
both represented copies of every common corner.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

theorem tiny_face_at (q : Nat) (hq : q<1797) (k : Fin 3)
    (hs : supported (Labels.labelAt (F0 q) k)) (b : Nat → Rat) :
    gradient rawPoint (coarseModel b) (F0 q)=vertexSlope (Labels.labelAt (F0 q) k) := by
  let f := F0 q
  let w := Labels.labelAt f k
  have hw : w∈[f.1,f.2.1,f.2.2] := by
    rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> simp [w,Labels.labelAt]
  have hc := slope_check q hq
  change ((decide (gradient rawPoint coarseRaw f=(FastTable.ag oldSlopes (slopeIndex q)).getD (0,0)) &&
    [f.1,f.2.1,f.2.2].all _) && ((!([f.1,f.2.1,f.2.2].any _)) || [f.1,f.2.1,f.2.2].all _))=true at hc
  have ha : ([f.1,f.2.1,f.2.2].any fun v => decide (supported v))=true :=
    List.any_eq_true.mpr ⟨w,hw,decide_eq_true hs⟩
  simp only [ha,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ho := List.all_eq_true.mp hc.1.2 w hw
  change (!decide (supported w) || (FastTable.ag oldVertexCode w).getD 0==slopeIndex q)=true at ho
  have hsw : supported w := hs
  simp only [decide_eq_true hsw,Bool.not_true,Bool.false_or,beq_iff_eq] at ho
  have hb (v : Nat) (hv : v∈[f.1,f.2.1,f.2.2]) : coarseModel b v=coarseRaw v := by
    obtain ⟨h0,h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp hc.2 v hv)
    simp only [coarseModel,rawHat,hatLabel,h0,h1,h2,ite_false,Rat.mul_zero,Rat.add_zero]
  change gradient rawPoint (coarseModel b) f=vertexSlope w
  rw [show gradient rawPoint (coarseModel b) f=gradient rawPoint coarseRaw f by
    simp only [gradient,hb f.1 (by simp),hb f.2.1 (by simp),hb f.2.2 (by simp)],
    hc.1.1,vertexSlope,ho]

def cornerProduct (P : Nat → Q2) (N : Nat) (e : W) (b : Nat → Rat) (z : Rat) (q : Nat) (k : Fin 3) :=
  scale2 (z*nominalHeight P (templateLift N tinyRaw) N e q k)
    (capG P (templateLift N (coarseModel b)) N (layoutOf P N e) q)

def productCode (i : Nat) (z : Rat) : Q2 :=
  if i=0 then (0,0) else
    let k := i-1
    scale2 (z*tinyRaw (k%901)) (rotateGradient (k/901) (vertexSlope (k%901)))

theorem corner_product_rank (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (b : Nat → Rat) (z : Rat) (q : Nat) (hq : q<1797) :
    ∃ j : Fin 7, ∀ k : Fin 3, let w := Labels.labelAt (F0 q) k
      rankAt j.val w<4004 ∧ tableCorner P N e q k=scaledPoint latticeDen (rankPoint (rankAt j.val w)) ∧
      cornerProduct P N e b z q k=productCode (code j.val w) z := by
  obtain ⟨j,_,_,hc⟩ := table_corner_rank P N e hP hd q hq
  have hplace (k : Fin 3) : tableCorner P N e q k=scaledPoint latticeDen
      (footprintI j.val (Labels.labelAt (F0 q) k)) := by
    obtain ⟨ha,hb,hh⟩ := hc k
    exact hh.trans (congrArg (scaledPoint latticeDen) (valid_rank j _ ha).2)
  have hg := gradient_at_placement P (templateLift N (coarseModel b)) N e hP hd q hq j hplace
  have heq : (fun v => templateLift N (coarseModel b) (sh N v)) = coarseModel b :=
    funext (templateLift_shift N _)
  rw [heq] at hg
  refine ⟨j,?_⟩
  intro k w
  obtain ⟨ha,hb,hh⟩ := hc k
  have hw : w<901 := slot_label_bound ha
  refine ⟨hb,hh,?_⟩
  unfold cornerProduct
  rw [nominal_height_template _ _ _ _ _ hq,templateLift_shift,hg]
  by_cases hs : supported w
  · change scale2 (z*tinyRaw w) _=_
    rw [tiny_face_at q hq k hs b]
    have h1 : 1+901*j.val+w≠0 := by omega
    simp only [code,hs,ite_true,productCode,h1,ite_false,show (1+901*j.val+w-1)%901=w by omega,
      show (1+901*j.val+w-1)/901=j.val by omega]
    rfl
  · change scale2 (z*tinyRaw w) _=_
    simp only [tiny_zero w hw hs,Rat.mul_zero,code,hs,ite_false,productCode,ite_true,scale2,Rat.zero_mul]

theorem product_at_common (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (b : Nat → Rat) (z : Rat) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (a d : Fin 3) (he : tableCorner P N e f a=tableCorner P N e g d) :
    cornerProduct P N e b z f a=cornerProduct P N e b z g d := by
  obtain ⟨j,hj⟩ := corner_product_rank P N e hP hd b z f hf
  obtain ⟨k,hk⟩ := corner_product_rank P N e hP hd b z g hg
  obtain ⟨jf,jp,je⟩ := hj a
  obtain ⟨kg,kp,ke⟩ := hk d
  have eq := equal_ranks _ _ jf kg (jp.symm.trans (he.trans kp))
  have hw (q : Nat) (hq : q<1797) (v : Fin 3) : Labels.labelAt (F0 q) v<901 := by
    obtain ⟨_,_,_,h⟩ := table_corner_rank P N e hP hd q hq
    exact slot_label_bound (h v).1
  rw [je,ke,rank_code _ _ j.isLt (hw f hf a) jf,rank_code _ _ k.isLt (hw g hg d) kg,eq]

#print axioms product_at_common
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
