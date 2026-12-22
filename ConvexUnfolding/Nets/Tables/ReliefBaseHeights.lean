module
public import ConvexUnfolding.Nets.TheoremT.RefBox
public import ConvexUnfolding.Nets.Heights.Localize
public import ConvexUnfolding.Nets.Heights.Bridges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Preliminary heights outside the two active seed interiors
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open Lean.Grind Std ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

theorem preliminary_height_box (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (j : Nat) (hj : j<901) :
    Bounded (refH o (sourceShift (srcN x) j)) 2 := by
  obtain ⟨r,hrj,hp⟩ := Con.RefSem.refPoint_prelim_closed x src hx o ho j hj
  obtain ⟨_,hTe,_,_,_,_,_,hT0,hT1⟩ := Con.source_link x src hx 0 0 o ho
  have hTn : 1≤srcT x := by rw [←hTe]; exact hT0
  have hok := boxRecOK_of j r hrj
  simp only [boxRecOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,hh⟩,_⟩ := hok
  have hdh : (0:Rat)<(glob.dh:Rat) := by exact_mod_cast glob_dh
  have u0 := boxCoord_unit 0 (Interface.srcT x) hTn
  have u1 := boxCoord_unit 1 (Interface.srcT x) hTn
  have u2 := boxCoord_unit 2 (Interface.srcT x) hTn
  have hT1' : (1:Rat) ≤ (Interface.srcT x:Rat) := hT1
  have hTpos : (0:Rat) < (Interface.srcT x:Rat) := by grind
  have ht3 : 0 ≤ 1/(Interface.srcT x:Rat) ∧ 1/(Interface.srcT x:Rat) ≤ 1 := by
    have hi := Rat.inv_pos.mpr hTpos
    refine ⟨by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt hi, ?_⟩
    have h := Rat.mul_le_mul_of_nonneg_right hT1' (Rat.le_of_lt hi)
    rw [Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt hTpos)] at h
    rw [Rat.div_def, Rat.one_mul]; exact h
  have hsum : (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
      boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)+boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat)+
      boxCoord 2 (Interface.srcT x)*((r.b2.val:Int):Rat)).abs ≤ 2*(glob.dh:Rat) := by
    have a0 := sp_abs r.h0
    have a1 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ ht3.1 ht3.2)) (sp_abs r.g)
    have a2 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u0.1 u0.2)) (sp_abs r.b0)
    have a3 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u1.1 u1.2)) (sp_abs r.b1)
    have a4 := Rat.le_trans (abs_mul_unit _ _ (abs_unit_of _ u2.1 u2.2)) (sp_abs r.b2)
    have hhq : ((r.h0.p+r.h0.n+(r.g.p+r.g.n)+(r.b0.p+r.b0.n)+(r.b1.p+r.b1.n)+(r.b2.p+r.b2.n) : Nat) : Rat) ≤
        ((2*glob.dh : Nat) : Rat) := by exact_mod_cast hh
    push_cast at hhq
    have t1 := abs_add_le (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
      boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)+boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat))
      (boxCoord 2 (Interface.srcT x)*((r.b2.val:Int):Rat))
    have t2 := abs_add_le (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat)+
      boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat)) (boxCoord 1 (Interface.srcT x)*((r.b1.val:Int):Rat))
    have t3 := abs_add_le (((r.h0.val:Int):Rat)+1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat))
      (boxCoord 0 (Interface.srcT x)*((r.b0.val:Int):Rat))
    have t4 := abs_add_le ((r.h0.val:Int):Rat) (1/(Interface.srcT x:Rat)*((r.g.val:Int):Rat))
    grind
  have hA := abs_scale _ _ _ hdh hsum
  unfold refH
  rw [hp]
  change Bounded (_*(1/(glob.dh:Rat))+_*0) 2
  rw [Rat.mul_zero,Rat.add_zero]
  exact ⟨Rat.le_trans (Rat.neg_le_neg hA) (neg_abs_le _),Rat.le_trans (le_abs _) hA⟩

theorem heightsAt_outside (H R : Nat → Rat) (v : Nat) (hv : v∉birthLabels) :
    heightsAt H R v=H v := by
  have hf (l : List (BirthRec × Nat)) (h : ∀ p∈l, v≠p.1.1) (K : Nat → Rat) :
      l.foldl (fun f p => birthStep f p.1 (R p.2)) K v=K v := by
    induction l generalizing K with
    | nil => rfl
    | cons p l ih =>
      rw [List.foldl_cons,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      simp only [birthStep,h p List.mem_cons_self,ite_false]
  apply hf activeBirths.zipIdx _ H
  intro p hp he
  apply hv
  have hm : p.1∈activeBirths := List.fst_mem_of_mem_zipIdx hp
  exact List.mem_map.mpr ⟨p.1,hm,he.symm⟩

def oldLabel (v : Nat) : Bool := decide (v<10 ∨ v=78 ∨ v=79 ∨ 148≤v)
private theorem born_new : birthSkel.all (fun b => !(oldLabel b.1))=true := by decide +kernel

theorem not_born (v : Nat) (h : oldLabel v=true) : v∉birthLabels := by
  intro hm
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
  have hs : skelOf b∈birthSkel := skel_ok ▸ List.mem_map.mpr ⟨b,hb,rfl⟩
  have hh := List.all_eq_true.mp born_new _ hs
  change !(oldLabel b.1)=true at hh
  rw [he,h] at hh
  contradiction

private def oldFace (f : Nat × Nat × Nat) : Bool := oldLabel f.1 && oldLabel f.2.1 && oldLabel f.2.2

private theorem base_regions : upperLit.all (fun f => oldFace f || allInM f (regM.getD 0 0) ||
    allInM f (regM.getD 68 0))=true := by decide +kernel

theorem base_regions_face (f : Nat × Nat × Nat) (hf : f∈upperLit) :
    (oldLabel f.1=true ∧ oldLabel f.2.1=true ∧ oldLabel f.2.2=true) ∨
    allInM f (regM.getD 0 0)=true ∨ allInM f (regM.getD 68 0)=true := by
  have h := List.all_eq_true.mp base_regions f hf
  simp only [Bool.or_eq_true,Bool.and_eq_true,oldFace] at h
  rcases h with (⟨⟨h1,h2⟩,h3⟩|h)|h
  · exact Or.inl ⟨h1,h2,h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

#print axioms preliminary_height_box
#print axioms base_regions_face
end ConvexUnfolding.SectionK.ReliefPackets
