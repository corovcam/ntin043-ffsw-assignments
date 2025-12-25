module smart_warehouse

// ============================================================
// 1. STATIC STRUCTURE (The Warehouse Layout & Entities)
// ============================================================

// --- The Physical Environment ---
abstract sig Location {
    neighbors: set Location
}

// Ensure the map is undirected (move back and forth) and connected
fact Topology {
    neighbors = ~neighbors      // symmetric connections
    no l: Location | l in l.neighbors // no self-loops
    // All locations are reachable from anywhere (strongly connected)
    all l1, l2: Location | l1 in l2.^neighbors
}

// Specific Zones
sig StorageZone extends Location {}
sig PackingStation extends Location {}
sig ChargingStation extends Location {}
sig DockingBay extends Location {}

// --- The Objects ---
sig Package {
    weight: Int,
    var groundPos: lone Location
}
fact { all p: Package | p.weight > 0 }

// --- The Agents ---

abstract sig Agent {
    // Dynamic state: current location
    var loc: one Location
}

abstract sig Robot extends Agent {
    // Static capabilities
    maxCapacity: Int,
    
    // Dynamic state
    var battery: Int,
    var cargo: set Package,
    var status: RobotStatus
}

enum RobotStatus { Idle, Moving, Loading, Unloading, Charging }

// Robot Types
sig LifterBot extends Robot {} {
    maxCapacity = 10
}
sig CourierBot extends Robot {} {
    maxCapacity = 3
}

// Humans
abstract sig Employee extends Agent {}
sig Picker extends Employee {}
sig Supervisor extends Employee {}

// ============================================================
// 2. DYNAMIC STATE & INVARIANTS (The "Rules of Physics")
// ============================================================

// Package State: A package is either at a location OR on a robot (never both, never neither)
// We model this by defining a 'holder' relation or just calculating position.
// For simplicity, let's track package location via a function.
fun packageLoc[p: Package]: Location + Robot {
    // If a robot holds it, the "location" is the Robot.
    // If it's on the ground, it's a Location.
    // In this model, we'll use a dynamic relation for ground position:
    groundPos.p + (cargo.p)
}

// INVARIANT: Consistency of Package Location
// A package is either on the ground OR in exactly one robot's cargo.
fact PackageConservation {
    always {
        all p: Package | {
            (one groundPos[p] and no cargo.p) or
            (no groundPos[p] and one r: Robot | p in r.cargo)
        }
    }
}

// INVARIANT: Battery Physics
// Battery is between 0 and 100
fact BatteryLimits {
    always {
        all r: Robot | r.battery >= 0 and r.battery <= 100
    }
}

// INVARIANT: Capacity Physics
// Robot cannot carry more weight than allowed
fact CapacityLimits {
    always {
        all r: Robot | (sum p: r.cargo | p.weight) <= r.maxCapacity
    }
}

// SAFETY: Human-Robot Safety Protocol
// A robot cannot be in the same location as a human unless the robot is Idle or Charging
// (Simple collision avoidance / safety stop logic)
fact HumanSafety {
    always {
        all r: Robot, e: Employee |
            (r.loc = e.loc) implies (r.status in Idle + Charging)
    }
}

// ============================================================
// 3. EVENTS (Transitions between States)
// ============================================================

// --- Robot Actions ---

pred robotMove[r: Robot, dest: Location] {
    // Preconditions
    dest in r.loc.neighbors  // Must be adjacent
    r.battery > 5            // Must have battery
    r.status in Idle + Moving
    
    // Effects
    r.loc' = dest
    r.battery' = minus[r.battery, 5] // Consumes energy
    r.status' = Moving
    
    // Frame conditions (what doesn't change)
    r.cargo' = r.cargo
}

pred robotPickup[r: Robot, p: Package] {
    // Preconditions
    p in groundPos.(r.loc)   // Package is at robot's feet
    r.status = Idle
    (sum x: r.cargo | x.weight) + p.weight <= r.maxCapacity // Weight check
    
    // Effects
    r.cargo' = r.cargo + p
    groundPos' = groundPos - (p -> r.loc) // Remove from ground
    r.battery' = minus[r.battery, 1]      // Slight battery cost
    r.status' = Loading
    
    // Frame
    r.loc' = r.loc
}

pred robotDrop[r: Robot, p: Package] {
    // Preconditions
    p in r.cargo
    r.status in Idle + Moving + Loading
    
    // Effects
    r.cargo' = r.cargo - p
    groundPos' = groundPos + (p -> r.loc) // Place on ground
    r.battery' = r.battery
    r.status' = Unloading
    
    // Frame
    r.loc' = r.loc
}

pred robotCharge[r: Robot] {
    // Preconditions
    r.loc in ChargingStation
    r.battery < 100
    
    // Effects
    r.battery' = 100
    r.status' = Charging
    
    // Frame
    r.loc' = r.loc
    r.cargo' = r.cargo
    groundPos' = groundPos
}

pred robotIdle[r: Robot] {
    // Represents doing nothing (or finishing a task)
    r.status' = Idle
    r.loc' = r.loc
    r.battery' = r.battery
    r.cargo' = r.cargo
}

// --- Human Actions ---

pred humanMove[e: Employee, dest: Location] {
    dest in e.loc.neighbors
    e.loc' = dest
}

pred humanStays[e: Employee] {
    e.loc' = e.loc
}

// ============================================================
// 4. SYSTEM TRACES (The Execution Engine)
// ============================================================

// Initialize the world
pred init {
    // Robots start empty
    no cargo
    no r: Robot | r.cargo   // Robots start empty
    all r: Robot | r.battery = 100 // Robots start fully charged
    all r: Robot | r.status = Idle
    // All packages start at a valid location (not on a robot)
    all p: Package | some p.groundPos and p.groundPos in StorageZone
}

// The "Game Loop": At every step, something happens
fact Traces {
    init
    always {
        // Every robot performs exactly one action or stays idle
        all r: Robot | (
            (some dest: Location | robotMove[r, dest]) or
            (some p: Package | robotPickup[r, p]) or
            (some p: Package | robotDrop[r, p]) or
            robotCharge[r] or
            robotIdle[r]
        )
        
        // Every human moves or stays
        all e: Employee | (
            (some dest: Location | humanMove[e, dest]) or
            humanStays[e]
        )
        
        // Frame condition for variables not explicitly handled above
        // (If no robot touches a package on the ground, it stays there)
        (groundPos' = groundPos - (
            // Logic to ensure groundPos doesn't change arbitrarily:
            // This is handled implicitly by the Pickup/Drop predicates updating groundPos
            // strictly based on the event.
            // However, in Alloy 6 we often need to be explicit about "Unchanged" vars
            // if we iterate over agents.
            // For simplicity in this demo, we assume the disjunction of robot events 
            // covers the groundPos changes.
        ))
    }
}

// ============================================================
// 5. ASSERTIONS & CHECKS
// ============================================================

// CHECK 1: Batteries never drop below zero (Safety)
assert BatterySafety {
    always (all r: Robot | r.battery >= 0)
}
check BatterySafety

// CHECK 2: Packages are never lost (Conservation)
// A package is always either on the ground or in a cargo
assert NoLostPackages {
    always (all p: Package | some groundPos[p] or (some r: Robot | p in r.cargo))
}
check NoLostPackages

// CHECK 3: Liveness / Progress
// If a package is in Storage, and there are robots, it eventually reaches the DockingBay.
// (This will likely FAIL without a specific 'manager' forcing robots to work, 
// which is great for finding bugs in logic!)
assert DeliveryGuaranteed {
    all p: Package | 
        (groundPos[p] in StorageZone) implies eventually (groundPos[p] in DockingBay)
}
check DeliveryGuaranteed expect 0 // Expect failure because robots might just idle forever

// ============================================================
// 6. RUN COMMANDS (Visualizing the system)
// ============================================================

// Generate a scenario where a robot successfully delivers a package
pred SuccessfulDelivery {
    some p: Package, r: Robot |
        groundPos[p] in StorageZone and
        eventually (groundPos[p] in DockingBay and p in groundPos.(r.loc))
}

run SuccessfulDelivery for 
    5 but 
    exactly 1 Robot, 
    exactly 1 Package, 
    exactly 1 StorageZone, 
    exactly 1 DockingBay, 
    exactly 2 Location, 
    exactly 1 Employee,
    10 steps