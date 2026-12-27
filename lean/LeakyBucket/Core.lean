namespace LeakyBucket

structure BucketConfiguration where
  capacity : Nat
  leakRate : Nat
  deriving Inhabited

structure BucketState where
  level : Nat
  lastUpdate : Nat
  deriving Inhabited

structure ProcessRequestResult where
  newState  : BucketState
  isAllowed : Bool

def BucketState.levelAfterLeak (config : BucketConfiguration) (now : Nat) (s : BucketState) : Nat :=
  if s.level >= leaked then s.level - leaked else 0
  where
    elapsed := now - s.lastUpdate
    leaked := elapsed * config.leakRate

def processRequest (config : BucketConfiguration) (now : Nat) (s : BucketState) : ProcessRequestResult :=
  if nextLevel < config.capacity then
    { newState := { level := nextLevel + 1, lastUpdate := max now s.lastUpdate },
      isAllowed := true }
  else
    { newState := s,
      isAllowed := false }
  where
    nextLevel := s.levelAfterLeak config now

end LeakyBucket
