module smart_warehouse_tasks

open util/ordering[State]

// ==========================================
// 1. STATIC STRUCTURE
// ==========================================

abstract sig Location {}

sig Zone extends Location {
  connectedTo : set Zone
}

sig ShelfZone extends Zone {}
sig DockZone extends Zone {}
sig ChargingZone extends Zone {}

abstract sig Agent {}
abstract sig Human extends Agent {}
sig Loader extends Human {}
sig Technician extends Human {}
sig Supervisor extends Human {}
sig Robot extends Agent {}

sig Package {}

sig Task {
  targetPkg : one Package,
  destination : one Zone
}

// Warehouse equipment anchored in zones
abstract sig Equipment {
  locatedAt : one Zone
}

sig PackingStation extends Equipment {}
sig Scanner extends Equipment {}

// ==========================================
// 2. DYNAMIC STATE
// ==========================================

enum TaskStatus { Pending, InProgress, Completed }

sig State {
  agentLoc : Agent -> one Zone,
  pkgLoc   : Package -> one (Zone + Robot),
  batteryLevel : Robot -> one Int,
  taskStatus : Task -> one TaskStatus,
  assignedTo : Task -> lone Robot,
  processed : set Package
} {
  // Invariants
  all r : Robot | lone p : Package | pkgLoc[p] = r
  
  // Battery limits (0-5)
  all r : Robot | batteryLevel[r] >= 0 and batteryLevel[r] <= 5
  
  // Allocation: A robot can only have ONE active task
  all r : Robot | lone t : Task | assignedTo[t] = r
  
  // Consistency: If assigned, must be InProgress
  all t : Task | (some assignedTo[t]) implies taskStatus[t] = InProgress

  // Processed packages are staged at the dock (and not held by a robot)
  all p : Package | (p in processed) implies (pkgLoc[p] in DockZone)
}

// ==========================================
// 3. TRANSITION OPERATIONS
// ==========================================

// --- Operation 1: Assign Task ---
pred assignTask[s, sn: State, r: Robot, t: Task] {
  // Preconditions
  s.taskStatus[t] = Pending
  no s.assignedTo.r
  s.batteryLevel[r] > 3
  
  // Effects
  sn.assignedTo = s.assignedTo + (t -> r)
  sn.taskStatus = s.taskStatus ++ (t -> InProgress)
  
  // Frame
  sn.agentLoc = s.agentLoc
  sn.pkgLoc = s.pkgLoc
  sn.batteryLevel = s.batteryLevel
}

// --- Operation 2: Smart Robot Step ---
pred robotStep[s, sn: State, r: Robot] {
  let t = s.assignedTo.r | 
    (some t) => (
      // === Active Task Logic ===
      // Check if we need to pick up the package
      (s.pkgLoc[t.targetPkg] != r) => (
        // Case: Robot does not have the package yet.
        // Check if the package is actually in a Zone (Not held by another robot)
        (s.pkgLoc[t.targetPkg] in Zone) => (
            let pkgZone = s.pkgLoc[t.targetPkg] |
            (s.agentLoc[r] = pkgZone) 
              => pickPackage[s, sn, r, t.targetPkg] 
              else moveTowards[s, sn, r, pkgZone]
        )
        else idle[s, sn] // Package is on another robot; wait.
      )
      else (
        (s.agentLoc[r] = t.destination)
          => completeTask[s, sn, r, t]
          else moveTowards[s, sn, r, t.destination]
      )
    )
    else (
      // === Idle Logic ===
      // Charge if low
      (s.batteryLevel[r] < 2) 
        => moveTowardsCharging[s, sn, r]
        else idle[s, sn]
    )
}

// --- Helper Actions ---

pred moveTowards[s, sn: State, r: Robot, target: Location] {
  // Need enough battery to actually move
  (s.batteryLevel[r] > 0) => (
    some z : Zone | {
      z in s.agentLoc[r].connectedTo
      sn.agentLoc = s.agentLoc ++ (r -> z)
      sn.batteryLevel = s.batteryLevel ++ (r -> minus[s.batteryLevel[r], 1])
      
      // Frame
      sn.pkgLoc = s.pkgLoc
      sn.taskStatus = s.taskStatus
      sn.assignedTo = s.assignedTo
    }
  ) else moveTowardsCharging[s, sn, r]
}

pred pickPackage[s, sn: State, r: Robot, p: Package] {
  // Effects
  sn.pkgLoc = s.pkgLoc ++ (p -> r)
  
  // Frame
  sn.agentLoc = s.agentLoc
  sn.batteryLevel = s.batteryLevel
  sn.taskStatus = s.taskStatus
  sn.assignedTo = s.assignedTo
}

pred completeTask[s, sn: State, r: Robot, t: Task] {
  // Effects
  sn.pkgLoc = s.pkgLoc ++ (t.targetPkg -> s.agentLoc[r])
  sn.taskStatus = s.taskStatus ++ (t -> Completed)
  sn.assignedTo = s.assignedTo - (t -> r)
  
  // Frame
  sn.agentLoc = s.agentLoc
  sn.batteryLevel = s.batteryLevel
}

pred moveTowardsCharging[s, sn: State, r: Robot] {
  (s.agentLoc[r] in ChargingZone) => (
    // Recharging
    sn.batteryLevel = s.batteryLevel ++ (r -> 5) and
    sn.agentLoc = s.agentLoc and
    sn.pkgLoc = s.pkgLoc and
    sn.taskStatus = s.taskStatus and
    sn.assignedTo = s.assignedTo and
    sn.processed = s.processed
  ) else (
    // Moving towards charger
    (s.batteryLevel[r] > 0) => (
      some z : Zone | {
        z in s.agentLoc[r].connectedTo
        sn.agentLoc = s.agentLoc ++ (r -> z)
        sn.batteryLevel = s.batteryLevel ++ (r -> minus[s.batteryLevel[r], 1])
        sn.pkgLoc = s.pkgLoc
        sn.taskStatus = s.taskStatus
        sn.assignedTo = s.assignedTo
        sn.processed = s.processed
      }
    ) else idle[s, sn]
  )
}

pred moveHuman[s, sn: State, h: Human, to: Zone] {
  let currentPos = s.agentLoc[h] | to in currentPos.connectedTo
  sn.agentLoc = s.agentLoc ++ (h -> to)
  
  sn.pkgLoc = s.pkgLoc
  sn.batteryLevel = s.batteryLevel
  sn.taskStatus = s.taskStatus
  sn.assignedTo = s.assignedTo
  sn.processed = s.processed
  all a : Agent - h | sn.agentLoc[a] = s.agentLoc[a]
}

pred idle[s, sn: State] {
  sn = s
}

// --- Human interactions at the dock ---

// A loader can process a package once it is delivered to a dock zone.
pred processAtDock[s, sn: State, h: Loader, p: Package] {
  s.agentLoc[h] in DockZone
  s.pkgLoc[p] in DockZone
  p not in s.processed

  sn.processed = s.processed + p

  // Frame
  sn.agentLoc = s.agentLoc
  sn.pkgLoc = s.pkgLoc
  sn.batteryLevel = s.batteryLevel
  sn.taskStatus = s.taskStatus
  sn.assignedTo = s.assignedTo
}

// ==========================================
// 4. FACTS & TRACES
// ==========================================

fact Init {
  all p : Package | first.pkgLoc[p] in ShelfZone
  all r : Robot | first.batteryLevel[r] = 5
  first.taskStatus = Task -> Pending
  no first.assignedTo
  no first.processed
}

fact Traces {
  all s : State - last | let sn = s.next |
    (some r : Robot, t : Task | assignTask[s, sn, r, t]) or
    (some r : Robot | robotStep[s, sn, r]) or
    (some h : Human, z : Zone | moveHuman[s, sn, h, z]) or
    (some h : Loader, p : Package | processAtDock[s, sn, h, p]) or
    idle[s, sn]
}

fact GraphTopology {
  connectedTo = ~connectedTo
  no iden & connectedTo
  all z1, z2 : Zone | z1 != z2 implies z2 in z1.^connectedTo
}

fact ZoneAndEquipmentUsage {
  some ShelfZone
  some DockZone
  some ChargingZone

  // Minimal but explicit hardware anchoring
  all ps : PackingStation | ps.locatedAt in DockZone
  all sc : Scanner | sc.locatedAt in DockZone
}

// ==========================================
// 5. RUN & CHECKS
// ==========================================

pred fulfillOrder {
  some t : Task |
    first.taskStatus[t] = Pending and
    last.taskStatus[t] = Completed
}

run fulfillOrder for 8 but 3 Zone, 1 Robot, 1 Package, 1 Task, 1 Human

pred deliverToDockAndProcess {
  some t : Task |
    t.destination in DockZone and
    last.taskStatus[t] = Completed
  some p : Package | p in last.processed
  some Loader
  some PackingStation
  some Scanner
}

run deliverToDockAndProcess for 9 but 3 Zone, 1 Robot, 1 Package, 1 Task, 2 Human, 1 Loader, 1 Technician, 1 PackingStation, 1 Scanner

assert NoWorkOnCompletedTasks {
  all s : State, t : Task, r : Robot |
    s.taskStatus[t] = Completed implies r not in s.assignedTo[t]
}

check NoWorkOnCompletedTasks for 10

assert NoTeleportation {
  all s : State - last, a : Agent |
    s.next.agentLoc[a] != s.agentLoc[a] implies s.next.agentLoc[a] in s.agentLoc[a].connectedTo
}

check NoTeleportation for 10

assert ProcessedOnlyAtDock {
  all s : State, p : Package |
    p in s.processed implies (s.pkgLoc[p] in DockZone)
}

check ProcessedOnlyAtDock for 10

assert BatteryIncreaseOnlyWhenCharging {
  all s : State - last, r : Robot |
    s.next.batteryLevel[r] > s.batteryLevel[r] implies s.agentLoc[r] in ChargingZone
}

check BatteryIncreaseOnlyWhenCharging for 10
