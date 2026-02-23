namespace LeakyBucket

structure TimeWindow where
  last : Nat
  now: Nat
  monotonic : now ≥ last

def TimeWindow.elapsed (t: TimeWindow): Nat :=
  t.now - t.last

structure BucketConfiguration where
  capacity : Nat
  leakRate : Nat

structure BucketState where
  level : Nat

def BucketState.levelAfterLeak (config: BucketConfiguration) (window: TimeWindow) (s: BucketState): Nat :=
  if s.level >= leaked then s.level - leaked else 0
  where
    leaked := window.elapsed * config.leakRate


def allowRequest (config: BucketConfiguration) (window: TimeWindow) (s: BucketState): Bool :=
  s.levelAfterLeak config window < config.capacity

def updateBucketState (config : BucketConfiguration) (window : TimeWindow) (s : BucketState) : BucketState :=
  if nextLevel < config.capacity then
    { s with level := nextLevel + 1 }
  else
    { s with level := nextLevel }
  where
    nextLevel := s.levelAfterLeak config window

example : allowRequest
  { capacity := 10, leakRate := 1 }
  { last := 0, now := 1, monotonic := by decide }
  { level := 10 } = true := by decide

/-! ## Safety Properties -/


theorem allowRequest_iff_below_capacity (c : BucketConfiguration) (window : TimeWindow) (s : BucketState) :
  allowRequest c window s = true ↔ s.levelAfterLeak c window < c.capacity := by
  simp [allowRequest]

/--/ Guarantee that allowing a request and updating the bucket are consistent: if a request is allowed,
     the bucket level increases by exactly one.
 -/
theorem update_consistent_with_decision (c : BucketConfiguration) (window : TimeWindow) (s : BucketState) :
    allowRequest c window s = true ↔
    (updateBucketState c window s).level = s.levelAfterLeak c window + 1 := by
  rw [allowRequest_iff_below_capacity]
  unfold updateBucketState
  simp only [updateBucketState.nextLevel]
  constructor
  · intro h; simp [if_pos h]
  · intro h
    split at h
    · rename_i hlt; exact hlt
    · simp at h


theorem levelAfterLeak_at_most_original (c : BucketConfiguration) (window : TimeWindow) (s : BucketState) :
  s.levelAfterLeak c window ≤ s.level := by
  unfold BucketState.levelAfterLeak
  split <;> omega


theorem update_preserves_capacity_bound (c : BucketConfiguration) (window : TimeWindow) (s : BucketState) :
  s.level ≤ c.capacity → (updateBucketState c window s).level ≤ c.capacity := by
  intro h_level_at_most_capacity
  unfold updateBucketState
  simp only [updateBucketState.nextLevel]
  split <;> simp
  · omega
  · have := levelAfterLeak_at_most_original c window s; omega

theorem request_allowed_after_level_plus_one_window (c : BucketConfiguration) (s : BucketState)
    (hLeak : c.leakRate > 0) (hCap : c.capacity > 0) :
    allowRequest c ⟨0, s.level + 1, by simp⟩ s = true := by
  rw [allowRequest_iff_below_capacity]
  have bucketDrains : s.levelAfterLeak c ⟨0, s.level + 1, Nat.zero_le _⟩ = 0 := by
    unfold BucketState.levelAfterLeak
    simp only [BucketState.levelAfterLeak.leaked, TimeWindow.elapsed, Nat.sub_zero]
    have leakRateNeverReducesAmount : ∀ n : Nat, n ≤ n * c.leakRate := fun n =>
      Nat.le_mul_of_pos_right n hLeak
    have windowLeaksAtLeastLevelPlusOne := leakRateNeverReducesAmount (s.level + 1)
    split <;> omega
  rw [bucketDrains]
  exact hCap
