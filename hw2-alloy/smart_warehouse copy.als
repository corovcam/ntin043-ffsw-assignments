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
    weight: Int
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

// Global mutable warehouse state (dynamic relations live here)
one sig World {
    // Mutable relation for packages on the floor/shelves
    var groundPos: Package -> lone Location
}

// Package State: A package is either at a location OR on a robot (never both, never neither)
// For simplicity, let's track package location via a function.
fun packageLoc[p: Package]: Location + Robot {
    // If a robot holds it, the "location" is the Robot.
    // If it's on the ground, it's a Location.
    p.(World.groundPos) + (cargo.p)
}

// INVARIANT: Consistency of Package Location
// A package is either on the ground OR in exactly one robot's cargo.
fact PackageConservation {
    always {
        all p: Package | {
            (one p.(World.groundPos) and no cargo.p) or
            (no p.(World.groundPos) and one r: Robot | p in r.cargo)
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
    r.battery' = r.battery - 5 // Consumes energy
    r.status' = Moving
    
    // Frame conditions (what doesn't change)
    r.cargo' = r.cargo
    World.groundPos' = World.groundPos
}

pred robotPickup[r: Robot, p: Package] {
    // Preconditions
    p in World.groundPos.(r.loc)   // Package is at robot's feet
    r.status = Idle
    (sum x: r.cargo | x.weight) + p.weight <= r.maxCapacity // Weight check
    
    // Effects
    r.cargo' = r.cargo + p
    World.groundPos' = World.groundPos - (p -> r.loc) // Remove from ground
    r.battery' = r.battery - 1                        // Slight battery cost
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
    World.groundPos' = World.groundPos + (p -> r.loc) // Place on ground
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
    World.groundPos' = World.groundPos
}

pred robotIdle[r: Robot] {
    // Represents doing nothing (or finishing a task)
    r.status' = Idle
    r.loc' = r.loc
    r.battery' = r.battery
    r.cargo' = r.cargo
    World.groundPos' = World.groundPos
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

pred stutterRobot[r: Robot] {
    r.loc' = r.loc
    r.battery' = r.battery
    r.cargo' = r.cargo
    r.status' = r.status
}

pred stutterEmployee[e: Employee] {
    e.loc' = e.loc
}

pred stutterWorld {
    World.groundPos' = World.groundPos
}

// Initialize the world
pred init {
    // Packages start in storage
    all p: Package | one p.(World.groundPos) and p.(World.groundPos) in StorageZone

    // Robots start empty / charged / idle
    all r: Robot | no r.cargo
    all r: Robot | r.battery = 100
    all r: Robot | r.status = Idle
}

// Exactly one agent acts per step (interleaving semantics)
pred step {
    // One robot acts, everyone else stutters
    (some r: Robot | {
        (some dest: Location | robotMove[r, dest]) or
        (some p: Package | robotPickup[r, p]) or
        (some p: Package | robotDrop[r, p]) or
        robotCharge[r] or
        robotIdle[r]
    }
    and all r2: Robot - r | stutterRobot[r2]
    and all e: Employee | stutterEmployee[e]
    )
    or
    // One human acts, everyone else (including World) stutters
    (some e: Employee | {
        (some dest: Location | humanMove[e, dest]) or
        humanStays[e]
    }
    and all e2: Employee - e | stutterEmployee[e2]
    and all r: Robot | stutterRobot[r]
    and stutterWorld
    )
}

fact Traces {
    init
    always step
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
    always (all p: Package | some p.(World.groundPos) or (some r: Robot | p in r.cargo))
}
check NoLostPackages

// CHECK 3: Liveness / Progress
// If a package is in Storage, and there are robots, it eventually reaches the DockingBay.
assert DeliveryGuaranteed {
    all p: Package |
        (some p.(World.groundPos) and p.(World.groundPos) in StorageZone)
        implies eventually (some p.(World.groundPos) and p.(World.groundPos) in DockingBay)
}
check DeliveryGuaranteed expect 0 // Expect failure because robots might just idle forever

// ============================================================
// 6. RUN COMMANDS (Visualizing the system)
// ============================================================

// Generate a scenario where a robot successfully delivers a package
pred SuccessfulDelivery {
    some p: Package, r: Robot |
        (some p.(World.groundPos) and p.(World.groundPos) in StorageZone) and
        eventually (p.(World.groundPos) in DockingBay and p in World.groundPos.(r.loc))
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