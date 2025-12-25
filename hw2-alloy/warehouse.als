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
sig Human extends Agent {} 
sig Robot extends Agent {}

sig Package {}

sig Task {
  targetPkg : one Package,
  destination : one Zone
}

// ==========================================
// 2. DYNAMIC STATE
// ==========================================

enum TaskStatus { Pending, InProgress, Completed }

sig State {
  agentLoc : Agent -> one Zone,
  pkgLoc   : Package -> one (Zone + Robot),
  batteryLevel : Robot -> one Int,
  taskStatus : Task -> one TaskStatus,
  assignedTo : Task -> lone Robot
} {
  // Invariants
  all r : Robot | lone p : Package | pkgLoc[p] = r
  
  // Battery limits (0-10)
  all r : Robot | batteryLevel[r] >= 0 and batteryLevel[r] <= 10
  
  // Allocation: A robot can only have ONE active task
  all r : Robot | lone t : Task | assignedTo[t] = r
  
  // Consistency: If assigned, must be InProgress
  all t : Task | (some assignedTo[t]) implies taskStatus[t] = InProgress
}

// ==========================================
// 3. TRANSITION OPERATIONS
// ==========================================

// --- Operation 1: Assign Task ---
pred assignTask[s, sn: State, r: Robot, t: Task] {
  // Preconditions
  s.taskStatus[t] = Pending
  no s.assignedTo.r
  s.batteryLevel[r] > 2
  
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
      (s.batteryLevel[r] < 5) 
        => moveTowardsCharging[s, sn, r]
        else idle[s, sn]
    )
}

// --- Helper Actions ---

pred moveTowards[s, sn: State, r: Robot, target: Location] {
  some z : Zone | {
    z in s.agentLoc[r].connectedTo
    sn.agentLoc = s.agentLoc ++ (r -> z)
    sn.batteryLevel = s.batteryLevel ++ (r -> minus[s.batteryLevel[r], 1])
    
    // Frame
    sn.pkgLoc = s.pkgLoc
    sn.taskStatus = s.taskStatus
    sn.assignedTo = s.assignedTo
  }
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
    sn.batteryLevel = s.batteryLevel ++ (r -> 10) and
    sn.agentLoc = s.agentLoc and
    sn.pkgLoc = s.pkgLoc and
    sn.taskStatus = s.taskStatus and
    sn.assignedTo = s.assignedTo
  ) else (
    // Moving towards charger
    some z : Zone | {
      z in s.agentLoc[r].connectedTo
      sn.agentLoc = s.agentLoc ++ (r -> z)
      sn.batteryLevel = s.batteryLevel ++ (r -> minus[s.batteryLevel[r], 1])
      sn.pkgLoc = s.pkgLoc
      sn.taskStatus = s.taskStatus
      sn.assignedTo = s.assignedTo
    }
  )
}

// --- Other Operations ---

pred moveHuman[s, sn: State, h: Human, to: Zone] {
  let currentPos = s.agentLoc[h] | to in currentPos.connectedTo
  sn.agentLoc = s.agentLoc ++ (h -> to)
  
  sn.pkgLoc = s.pkgLoc
  sn.batteryLevel = s.batteryLevel
  sn.taskStatus = s.taskStatus
  sn.assignedTo = s.assignedTo
  all a : Agent - h | sn.agentLoc[a] = s.agentLoc[a]
}

pred idle[s, sn: State] {
  sn = s
}

// ==========================================
// 4. FACTS & TRACES
// ==========================================

fact Init {
  all p : Package | first.pkgLoc[p] in ShelfZone
  all r : Robot | first.batteryLevel[r] = 10
  first.taskStatus = Task -> Pending
  no first.assignedTo
}

fact Traces {
  all s : State - last | let sn = s.next |
    (some r : Robot, t : Task | assignTask[s, sn, r, t]) or
    (some r : Robot | robotStep[s, sn, r]) or
    (some h : Human, z : Zone | moveHuman[s, sn, h, z]) or
    idle[s, sn]
}

fact GraphTopology {
  connectedTo = ~connectedTo
  no iden & connectedTo
  all z1, z2 : Zone | z1 != z2 implies z2 in z1.^connectedTo
}

// ==========================================
// 5. RUN & CHECKS
// ==========================================

pred fulfillOrder {
  some t : Task |
    first.taskStatus[t] = Pending and
    last.taskStatus[t] = Completed
}

run fulfillOrder for 8 but 5 int, 3 Zone, 1 Robot, 1 Package, 1 Task, 1 Human

assert NoWorkOnCompletedTasks {
  all s : State, t : Task, r : Robot |
    s.taskStatus[t] = Completed implies r not in s.assignedTo[t]
}

check NoWorkOnCompletedTasks for 10 but 5 int