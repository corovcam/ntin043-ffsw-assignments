module smart_warehouse

open util/ordering[State]

// ==========================================
// 1. STATIC STRUCTURE (Layout & Entities)
// ==========================================

// --- Environment ---

abstract sig Location {}

// Zones are the nodes in our warehouse graph
sig Zone extends Location {
  // The physical connections (virtual roads/tracks)
  connectedTo : set Zone
}

// Specific types of zones
sig ShelfZone extends Zone {}    // Where packages are stored
sig DockZone extends Zone {}     // Where packages enter/leave
sig ChargingZone extends Zone {} // For robots

// --- Agents ---

abstract sig Agent {}

// Human Employees
abstract sig Employee extends Agent {}
sig Picker extends Employee {}      // Works in aisles picking items
sig Supervisor extends Employee {}  // Oversees operations

// Robots (Autonomous Mobile Robots)
sig Robot extends Agent {
  // Static capabilities could go here (e.g., max load)
}

// --- Items ---
sig Package {}

// ==========================================
// 2. DYNAMIC STATE
// ==========================================

sig State {
  // Agent locations
  agentLoc : Agent -> one Zone,
  
  // Package locations: can be in a Zone OR held by a Robot
  pkgLoc : Package -> one (Zone + Robot),
  
  // Robot Status
  batteryLevel : Robot -> one Int
} {
  // Invariants on every state:
  
  // 1. Robot Capacity: A robot can carry at most one package at a time
  all r : Robot | lone p : Package | pkgLoc[p] = r

  // 2. Battery limits (abstract integer logic)
  all r : Robot | batteryLevel[r] >= 0 and batteryLevel[r] <= 10
}

// ==========================================
// 3. TRANSITION OPERATIONS
// ==========================================

// --- Helper Predicates ---

// Returns the set of packages currently held by a specific robot in a specific state
fun carrying[s: State, r: Robot] : set Package {
  s.pkgLoc.r
}

// --- Operations ---

// Operation 1: Move Robot
// A robot moves from one zone to a connected zone.
pred moveRobot[s, sn: State, r: Robot, to: Zone] {
  // Preconditions:
  let currentPos = s.agentLoc[r] |
    to in currentPos.connectedTo   // Must follow tracks
  
  // Effects:
  sn.agentLoc[r] = to              // Update location
  sn.agentLoc = s.agentLoc ++ (r -> to)
  
  // Frame Conditions (what doesn't change):
  sn.pkgLoc = s.pkgLoc             // Packages stay where they are (relative to holder)
  sn.batteryLevel = s.batteryLevel // (Ignoring battery drain for simplicity here)
  
  // Other agents don't move
  all a : Agent - r | sn.agentLoc[a] = s.agentLoc[a]
}

// Operation 2: Pick Package
// A robot picks up a package from a Shelf or Dock.
pred pickPackage[s, sn: State, r: Robot, p: Package] {
  // Preconditions:
  let rPos = s.agentLoc[r] | {
    s.pkgLoc[p] = rPos        // Package must be in the same zone as robot
    no s.carrying[r]          // Robot must be empty
    rPos in (ShelfZone + DockZone) // Can only pick at storage or docks
  }

  // Effects:
  sn.pkgLoc = s.pkgLoc ++ (p -> r) // Package is now "on" the robot

  // Frame Conditions:
  sn.agentLoc = s.agentLoc
  sn.batteryLevel = s.batteryLevel
}

// Operation 3: Drop Package
// A robot drops a package at its current location.
pred dropPackage[s, sn: State, r: Robot, p: Package] {
  // Preconditions:
  s.pkgLoc[p] = r // Robot must be holding the package

  // Effects:
  let rPos = s.agentLoc[r] |
    sn.pkgLoc = s.pkgLoc ++ (p -> rPos) // Package is now in the Zone

  // Frame Conditions:
  sn.agentLoc = s.agentLoc
  sn.batteryLevel = s.batteryLevel
}

// Operation 4: Human Moves
// Humans might have more freedom or different constraints than robots
pred moveHuman[s, sn: State, h: Employee, to: Zone] {
  // Preconditions:
  let currentPos = s.agentLoc[h] |
    to in currentPos.connectedTo

  // Effects:
  sn.agentLoc = s.agentLoc ++ (h -> to)
  
  // Frame Conditions:
  sn.pkgLoc = s.pkgLoc
  sn.batteryLevel = s.batteryLevel
  all a : Agent - h | sn.agentLoc[a] = s.agentLoc[a]
}

// Operation 5: Idle (No Change)
pred idle[s, sn: State] {
  sn = s
}

// ==========================================
// 4. TRACES (System Behavior)
// ==========================================

// Initial state constraints
fact Init {
  let s0 = first | {
    // Packages start in zones, not on robots
    all p : Package | s0.pkgLoc[p] in Zone
    // Robots start fully charged
    all r : Robot | s0.batteryLevel[r] = 10
  }
}

// State transitions
fact Traces {
  all s : State - last | let sn = s.next |
    (some r : Robot, z : Zone | moveRobot[s, sn, r, z]) or
    (some r : Robot, p : Package | pickPackage[s, sn, r, p]) or
    (some r : Robot, p : Package | dropPackage[s, sn, r, p]) or
    (some h : Employee, z : Zone | moveHuman[s, sn, h, z]) or
    idle[s, sn]
}

// Topology Fact: Connectivity is symmetric (roads are two-way)
fact GraphTopology {
  connectedTo = ~connectedTo // If A -> B, then B -> A
  no iden & connectedTo      // No self-loops (optional)
  all z1, z2 : Zone | z1 != z2 implies z2 in z1.^connectedTo // Ensure the map is connected so a path actually exists
}

// ==========================================
// 5. ASSERTIONS & CHECKS
// ==========================================

// Assertion 1: Teleportation Safety
// A robot should never move to a location that is not connected to its previous one
assert NoTeleportation {
  all s : State - last, r : Robot |
    let sn = s.next |
      s.agentLoc[r] != sn.agentLoc[r] implies 
      sn.agentLoc[r] in s.agentLoc[r].connectedTo
}

// Assertion 2: Package Continuity
// If a package moves, it must be because a robot picked it up or moved while holding it
assert PackagesDontMoveThemselves {
  all s : State - last, p : Package |
    let sn = s.next |
      s.pkgLoc[p] != sn.pkgLoc[p] implies (
        // Case A: It was picked up (now on a robot)
        (sn.pkgLoc[p] in Robot) or 
        // Case B: It was dropped (was on a robot)
        (s.pkgLoc[p] in Robot) or
        // Case C: It moved because the robot holding it moved
        (s.pkgLoc[p] in Robot and sn.pkgLoc[p] = s.pkgLoc[p]) // (Actually, in this model relative location stays 'Robot', so this is trivial, but good to check logic)
      )
}

// Assertion 3: Safety Hazard (Example)
// Check if a robot and a human ever end up in the same zone 
// (This might be a violation in a strict system, or allowed in a collaborative one. 
// We assert it creates a "Hazard" to see if Alloy finds instances.)
pred Hazard[s: State] {
  some z : Zone | 
    (some r : Robot | s.agentLoc[r] = z) and 
    (some h : Employee | s.agentLoc[h] = z)
}
// We expect this MIGHT happen, so we can run a command to find it.

// ==========================================
// 6. RUN COMMANDS
// ==========================================

pred deliveryScenario {
  some s : State | some p : Package |
    // 1. Start: Package on Shelf
    first.pkgLoc[p] in ShelfZone 
    and
    // 2. End: Package is physically at the Dock (dropped)
    s.pkgLoc[p] in DockZone
}


run deliveryScenario for 10 but 5 int, 4 Zone, 2 Robot, 1 Package, 1 Employee

// SAFETY CHECKS
check NoTeleportation for 3 but 5 int, 4 Zone, 2 Robot, 1 Package
check PackagesDontMoveThemselves for 3 but 5 int, 4 Zone, 2 Robot, 1 Package

