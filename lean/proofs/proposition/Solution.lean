import Target
import Separate

open Tile Finset

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  let B := cells k
  let U := B.image (block k)
  have ne := (connected k hk).1
  have ib : Set.InjOn (block k) B := by
    intro z hz w hw eq
    obtain ⟨x,hx⟩ := ne
    have p : move k z x ∈ block k w := eq ▸ mem_image_of_mem _ hx
    obtain ⟨y,hy,e⟩ := mem_image.mp p
    exact separate hz hw hx hy e.symm
  have count : U.card = k^2 := (card_image_of_injOn ib).trans (size k)
  have one (s : Finset Point) (hs : s ∈ U) : s.card = k^2 ∧ ferudunConnected s := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    exact ⟨(card_image_of_injective _ (inject k z)).trans (size k),lift_connected k hk z⟩
  have unique (s) (hs : s ∈ U) (t) (ht : t ∈ U) (x) (a : x ∈ s) (b : x ∈ t) : s = t := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    obtain ⟨q,hq,e⟩ := mem_image.mp b
    exact congrArg _ (separate hz hw hp hq e.symm)
  have all : U.biUnion id = cells (k^2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s,hs,a⟩ := mem_biUnion.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      exact inside hz hp
    · rw [card_biUnion, size]
      · simp only [id_eq]
        rw [sum_congr rfl (fun s hs => (one s hs).1),sum_const,smul_eq_mul,count,pow_two (k^2)]
      · intro s hs t ht e
        exact disjoint_left.mpr (fun {x} a b => e (unique s hs t ht x a b))
  refine ⟨U,B,⟨count,one,?_,?_,unique⟩,fun _ => Tile.mem,?_⟩
  · intro s hs t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact Tile.trans hz hw
  · intro x
    rw [← Tile.mem,← all,mem_biUnion]
    rfl
  · intro s hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    choose b hb using mult hz
    refine ⟨Equiv.refl _,sign z,fun i => (k : ℤ) * b i,sgn z,?_⟩
    unfold block
    apply image_congr
    intro x _
    funext i
    simp only [Equiv.refl_apply,move,hb]
    ring
