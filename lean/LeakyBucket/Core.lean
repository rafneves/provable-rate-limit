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


theorem update_consistent_with_allow (c : BucketConfiguration) (window : TimeWindow) (s : BucketState) :
  (allowRequest c window s = true) → (updateBucketState c window s).level = (s.levelAfterLeak c window) + 1 :=
by
  sorry

theorem update_preserves_capacity_bound (c : BucketConfiguration) (window : TimeWindow) (s : BucketState) :
  s.level ≤ c.capacity → (updateBucketState c window s).level ≤ c.capacity :=
by
  sorry




end LeakyBucket
