import Target
import RightPowers

open RightPowers

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨id,Computable.id,?_⟩
  intro k hk
  refine ⟨hk,⟨2,by decide,pulse k,?_,nonper k⟩,?_⟩
  · intro i
    obtain ⟨d,hd,dk,h⟩ := upper hk (i+1)
    refine ⟨d,hd,dk,?_⟩
    intro j a
    simp only [listCnt]
    exact h j.val j.isLt a
  · intro r w _ hw
    apply periodic (k := k)
    intro i
    obtain ⟨d,hd,dk,h⟩ := hw (i-1)
    change d ≤ k-1 at dk
    refine ⟨d,hd,by omega,?_⟩
    intro j hj a
    have H := h ⟨j,hj⟩ a
    simpa only [listCnt, sub_add_cancel] using H
