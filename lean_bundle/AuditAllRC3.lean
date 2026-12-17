import DetectionOrders

open Lean
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let mut rocketCount : Nat := 0
  let mut doCount : Nat := 0
  let mut constCount : Nat := 0
  let mut uniqueNames : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let isR := (`Rocket).isPrefixOf mod
    let isD := (`DetectionOrders).isPrefixOf mod
    if isR || isD then
      if isR then rocketCount := rocketCount + 1
      if isD then doCount := doCount + 1
      logInfo m!"MODULE {mod} {data.constNames.size}"
      for name in data.constNames do
        let deps ← collectAxioms name
        for a in deps do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {name}"
        constCount := constCount + 1
        uniqueNames := uniqueNames.insert name
  logInfo m!"CENSUS {constCount} module entries ({uniqueNames.size} distinct names) in {rocketCount} Rocket and {doCount} DetectionOrders modules"
