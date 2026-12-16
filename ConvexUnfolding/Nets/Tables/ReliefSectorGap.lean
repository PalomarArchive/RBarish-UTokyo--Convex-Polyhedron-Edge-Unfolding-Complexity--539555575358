module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRecordSound

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The horizontal contact with face 281 at source vertex one
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionK.WindingGap
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionC.DyadicBounds

def sectorValue (g : Nat) (i : Int) : Coeff :=
  let p := placedPoint 6 1
  let d : Q2 := (-1,0)
  let b := baseProjection 6 281 1 6 g 0 p d
  let a := generatorProjection 1 p d
  (b.1+(i:Rat)*a.1,b.2+(i:Rat)*a.2)

def scalarLeaf (v : Coeff) :=
  let D := lcmPair v
  leaf (iPair D v) ((D/2^900:Nat):Int)

def sourceOne (g : Nat) := let f := F0 g; [f.1,f.2.1,f.2.2].contains 1

def sectorTest (g : Nat) := !(sourceOne g) || ([-1,0,1] : List Int).all (fun i => scalarLeaf (sectorValue g i))

set_option maxRecDepth 16000 in
theorem sector_tested : (List.range' 140 141).all sectorTest=true := by decide +kernel

theorem scalar_gap (v : Coeff) (T : Nat) (hT : 1≤T) (h : scalarLeaf v=true) :
    let e := radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat) := by
  let D := lcmPair v
  have hD : 0<D := Nat.lcm_pos v.1.den_pos v.2.den_pos
  let r := iPair D v
  have hs := scaled_point_sound r D 900 T hD hT (leaf_sound r _ _ (by exact_mod_cast hT) h)
  have h1 : (r.1:Rat)=v.1*(D:Rat) := integerize_scaled D v.1 (Nat.dvd_lcm_left _ _)
  have h2 : (r.2:Rat)=v.2*(D:Rat) := integerize_scaled D v.2 (Nat.dvd_lcm_right _ _)
  have hn : (D:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hD
  have he : ((r.1:Rat)+(r.2:Rat)/(T:Rat))/(D:Rat)=v.1+v.2/(T:Rat) := by
    rw [h1,h2]
    rw [show v.1*(D:Rat)+v.2*(D:Rat)/(T:Rat)=(v.1+v.2/(T:Rat))*(D:Rat) by simp only [Rat.div_def]; grind,
      Rat.mul_div_cancel hn]
  simpa only [he] using hs

theorem sector_gap (g : Nat) (hlo : 140≤g) (hhi : g<281) (hw : sourceOne g=true)
    (k : Nat → Int) (hk : -1≤k 1 ∧ k 1≤1) (hz : ∀ i, i<29 → i≠1 → k i=0)
    (T : Nat) (hT : 1≤T) :
    let v := recordValue 6 281 1 6 g 0 (placedPoint 6 1) (-1,0) k
    let e := radius 900/(T:Rat)
    v.1+v.2/(T:Rat)< -e ∨ e<v.1+v.2/(T:Rat) := by
  have hh := List.all_eq_true.mp sector_tested g (List.mem_range'_1.mpr ⟨hlo,by omega⟩)
  simp only [sectorTest,hw,Bool.not_true,Bool.false_or] at hh
  have hm : k 1∈([-1,0,1] : List Int) := by simp only [List.mem_cons,List.mem_singleton]; omega
  have h := scalar_gap _ T hT (List.all_eq_true.mp hh (k 1) hm)
  have hs : termsOn 6 6=[0,1,2,3,4] := by decide +kernel
  have e : recordValue 6 281 1 6 g 0 (placedPoint 6 1) (-1,0) k=sectorValue g (k 1) := by
    rw [record_value_components,hs]
    simp only [sectorValue,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      hz 0 (by decide) (by decide),hz 2 (by decide) (by decide),hz 3 (by decide) (by decide),
      hz 4 (by decide) (by decide),Rat.intCast_zero,Rat.zero_mul,Rat.zero_add,Rat.add_zero]
  simpa only [e] using h

#print axioms sector_gap
end ConvexUnfolding.SectionK.ReliefPackets.Winding
