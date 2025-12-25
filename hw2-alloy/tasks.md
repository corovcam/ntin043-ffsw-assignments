# Automated Smart Warehouse

This homework is solved in Alloy. The model is implemented in `warehouse.als` file.

It specifies a **partially automated warehouse** with:

- packages (items),
- robots moving packages across zones,
- humans with distinct roles,
- a connected warehouse topology (virtual “roads”),
- basic equipment at docks,
- a dynamic trace semantics (steps over time).

## Task 2 – Documentation

### High-level architecture

The model separates the system into:

1) **Static structure** (types and relations)
   - Zones (`ShelfZone`, `DockZone`, `ChargingZone`) connected via a graph (`connectedTo`).
   - Agents: robots and humans (with subroles `Loader`, `Technician`, `Supervisor`).
   - Packages and tasks.
   - Equipment located in zones (`PackingStation`, `Scanner`).

2) **Dynamic behavior** (state + transitions)
   - `State` captures runtime properties (where agents are, where packages are, battery levels, task status, task assignments, and which packages were processed).
   - `util/ordering[State]` provides a dynamic state properties (i.e., `first`, `next`, `last`)

### Key design decisions

#### 1) Zones as the main spatial abstraction

Everything is discrete:

- `agentLoc : Agent -> one Zone`
- `pkgLoc : Package -> one (Zone + Robot)`

This makes movement and reachability constraints easy to express in a graph. The invariant `GraphTopology` ensures the warehouse is fully connected and undirected.

#### 2) Package location can be a zone *or* a robot

`pkgLoc` uses a union type `(Zone + Robot)`:

- if `pkgLoc[p] in Zone`, package `p` is sitting somewhere,
- if `pkgLoc[p] in Robot`, that robot is carrying the package.

A robot holds at most one package, which can be checked using this function.


#### 3) Task lifecycle and assignment discipline

Tasks have three statuses (`Pending`, `InProgress`, `Completed`).

- `assignedTo : Task -> lone Robot` means tasks can be unassigned or assigned to exactly one robot.
- The state invariant enforces that if a task is assigned, it must be `InProgress`.
- Another invariant enforces a robot can have at most one active task.

#### 4) Dynamic semantics via explicit transitions + frame conditions

Each operation is a predicate `pred op[s, sn: State, ...]` describing a relation between “current” and “next” state.

Important patterns used:

- `++` is used to update one mapping entry (e.g., update battery for one robot).
- `+` and `-` update relations/sets for assignments.
- rest of state fields not changed by an operation are explicitly kept equal.

#### 5) “Smart” robot policy is modeled declaratively

The robot step (`robotStep`) is a policy:

- If assigned and not holding the package: go toward the package zone and pick it up on arrival.
- If holding the package: go toward destination and complete the task on arrival.
- If idle (without an active task) and low battery: go charge.

Movement itself is **nondeterministic**: `moveTowards` chooses any connected neighbor zone (in practice robots would use pathfinding, but this is abstracted away here).

#### 6) Human interaction: processing at the dock

`processAtDock` lets a `Loader` mark a package as `processed` once it is in a `DockZone`.

Robots deliver to the docks, but humans (or dock stations) do the final packing/scanning/handover.

### How to run / check

Open `warehouse.als` in Alloy Analyzer and execute:

- `run fulfillOrder ...` to see a trace where at least one task goes from `Pending` to `Completed`.
- `run deliverToDockAndProcess ...` to see a trace where a task delivers to a `DockZone` and a `Loader` processes a package.
- `check ...` for assertions such as `NoTeleportation` or battery sanity. (these only search a limited state space to find counterexamples)

## Task 3 – Evaluation of the Model

### Abstraction Level

The model abstracts away geometry, timing, congestion/collisions, and failures. Space is a graph of zones, time is a bounded sequence of discrete steps, and “processing” is modeled as marking a package as `processed` at the dock.

### Over- vs Under-Specification

**Over-specified:**

* `GraphTopology` enforces a fully connected, undirected layout.
* `processed => pkgLoc in DockZone` keeps processed packages at the dock forever.
* `assignTask` requires `batteryLevel > 3`, which encodes a strict policy.
* One robot can only carry one package at a time.
* Only one robot type.

**Under-specified:**

* `moveTowards` can pick any neighbor (it ignores the `target` parameter), so robots may wander.
* No liveness/fairness: the trace can keep doing `idle` steps forever.
* Helper predicates (`pickPackage`, `completeTask`) don’t encode all their own preconditions (they rely on the calling policy).
* No robot-robot or robot-human coordination.
* No error handling: blocked paths, robot failures (e.g. drained battery mid-task, maintenance), etc.

### Ambiguity vs Precision

**Precise:** allocation constraints (one active task per robot), battery bounds, assignment/status consistency, and adjacency-only movement (`NoTeleportation`).

**Ambiguous:** what one “step” means (time/distance), and what “processed” implies beyond dock staging.

### Completeness

Covered: task assignment, robot pickup/delivery, charging, and human dock processing (`processAtDock`). Missing: multi-robot coordination (collision avoidance/deadlocks), richer task lifecycle (cancel/reassign), and exception paths (blocked lanes, robot failures).


## Task 4 – Opinion

Compared to Maude, I liked Alloy much more because it felt easier to use and iterate on: writing constraints is fairly direct, and the Alloy Analyzer workflow (instances, graph visualizations, and counterexample search) is quite intuitive, so you quickly get feedback on whether your idea makes sense. I also appreciated the general tooling experience, including being able to work comfortably with an extension in VS Code and then validate behavior in the Analyzer. The main downside I ran into is debugging “nothing found” situations: when the solver cannot find an instance (or cannot find a counterexample) within a limited scope, it is not always clear whether the model is truly correct/consistent or just over-constrained in that small search space, and conversely a model can look fine in small scopes but still break in larger ones, so you need discipline in varying scopes and not over-trusting bounded results.
