import LeakyBucket.Core

private initialize isConfigured : IO.Ref Bool ←
  IO.mkRef false

private initialize bucketConfiguration : IO.Ref LeakyBucket.BucketConfiguration ←
  IO.mkRef { capacity := 0, leakRate := 0 }

private initialize bucketState : IO.Ref LeakyBucket.BucketState ←
  IO.mkRef { level := 0, lastUpdate := 0 }

-- Returns 0 on success, -1 if already configured.
@[export leaky_bucket_impl_configure]
def configureRateLimiter (capacity leakRatePerSec : UInt64) : IO Int8 := do
  let alreadyConfigured ← isConfigured.get
  if alreadyConfigured then return -1
  isConfigured.set true
  bucketConfiguration.set { capacity := capacity.toNat, leakRate := leakRatePerSec.toNat }
  bucketState.set { level := 0, lastUpdate := 0 }
  return 0

-- Returns 1 if allowed, 0 if denied, -1 on internal error.
-- IO return type means Lean owns the clock and this is a proper function,
-- not a module-init constant (the documented fix for the zero-argument CAF issue).
@[export leaky_bucket_impl_process_request]
def processRequestFFI : IO Int8 := do
  let nowSec := (← IO.monoNanosNow) / 1_000_000_000
  let cfg ← bucketConfiguration.get
  let st  ← bucketState.get
  let result := LeakyBucket.processRequest cfg nowSec st
  bucketState.set result.newState
  return if result.isAllowed then 1 else 0
