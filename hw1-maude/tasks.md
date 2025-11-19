# AUTOCARS - Control System for Autonomous Cars

## Task 1 – Maude Specification

The Maude specification is contained in the file `autocars.maude`.

Load the file in Maude and run the test cases defined at the bottom of the file to see the model in action.

```shell
maude

load autocars.maude
rew [6] in AUTOCARS-TESTS : demo1 .
...
```

## Task 2 – Documentation

The specification models an autonomous car as a **message-driven, object-oriented system**.  
Each car consists of subsystems (Engine, Brake, Wheel, SensorHub, Perception, Control) coordinated by messages and rewrite rules.

### Top-Level Architecture

```mermaid
flowchart TD

    World -->|tick| SensorHubA
    World -->|tick| SensorHubB

    SensorHubA -->|sample| PerceptionA
    SensorHubB -->|sample| PerceptionB

    PerceptionA -->|"sense(Event)"| ControlA
    PerceptionB -->|"sense(Event)"| ControlB

    ControlA -->|"cmd(Action)"| CarA
    ControlB -->|"cmd(Action)"| CarB

    CarA --> EngineA & BrakeA & WheelA
    CarB --> EngineB & BrakeB & WheelB

    World -->|queryLight| TrafficLight
    TrafficLight -->|replyLight| ControlA & ControlB

    CarA -->|v2vHazard| CarB
    CarB -->|v2vHazard| CarA
```

### Data Flow (Sensor → Perception → Control → Actuators)

```mermaid
sequenceDiagram
    participant W as World
    participant SH as SensorHub
    participant P as Perception
    participant C as Control
    participant Car as Car
    participant Act as Engine/Brake/Wheel

    W->>SH: tick
    SH->>SH: sample
    SH->>P: sense(P, Event)
    P->>C: decide(C)
    C->>Car: cmd(Car, Action)
    Car->>Act: setThrottle / setBrake / setWheel
```

### Key Concepts

#### Sensors and Perception

* `SensorHub` collects raw integer readings.
* `perceiveEvent` is a **pure abstraction**:

  * Lidar → obstacle detection
  * Radar → lead vehicle detection
  * Camera → pedestrian detection
  * Otherwise → lane OK
* No real sensor processing is modeled—only integer thresholds and simple conditions.

#### Control Logic

Maps events to deterministic actions:

* **obstacle** → Brake / HardBrake / SteerLeft (if far enough)
* **pedestrian** → Stop / HardBrake
* **car ahead** → Brake / Keep
* **red light** → Stop
* **lane OK** → Keep

#### Actuators

* Engine: adjusts throttle
* Brake: sets braking force
* Wheel: sets steering angle

Rules enforce valid ranges, providing a simplified abstraction of physical hardware.

#### Communication

* **Traffic light protocol**: query + reply.
* **V2V**: 
  * **Receiving**: hazard message forces emergency action.
  * **Sending**: if a car decides to `HardBrake`, it broadcasts a hazard message to others.


## Task 3 – Test Cases

Found in the `AUTOCARS-TESTS` module at the bottom of `autocars.maude`.

## Task 4 – Evaluation of the Model

### Abstraction Level

The model abstracts away:

* continuous physics,
* detailed perception algorithms,
* multi-lane geometry,
* real communication protocols,
* real-time behavior.

It keeps only **logical structure** (sensors → perception → control → actuation), i.e. high-level system architecture

### Over- vs Under-Specification

**Over-specified:**

* Control decisions are deterministic and fixed.
* No nondeterminism or alternative safe actions.

**Under-specified:**

* Sensor noise, failures, delays are ignored.
* V2V and traffic lights use extremely simple message patterns.
* V2V does not check car spatial relationships (lead/follow, etc.).
* No collision checking or environment evolution rules.

### Ambiguity vs Precision

**Precise:**

* Object structure, message signatures, and rule behavior.
* Control logic and state transitions.

**Ambiguous:**

* Units for distances/speeds/world ticks.
* Interpretation of sensor integer ranges.

### Completeness

The model covers these scenarios:

* normal driving
* obstacle avoidance (braking or steering)
* pedestrian detection
* car-following behavior
* traffic-light compliance
* V2V hazard communication (sending and receiving)

The model is **not complete** for general autonomous driving but hopefully complete relative to the assignment scope.

---

## Task 5 – Opinion

The specification language seems quite antique, with a weird similarity to Haskell (which I already used, and would prefer it if there existed like a library for specifications) and I think it is just terribly complicated to use for the the primary use-case of this task to model such a complicated system. I would prefer a language to be primarily tailored for modeling big systems, with easy-to-read documentation, more tutorials, more examples, better IDE support, debugger, basically anything that makes learning such a language not a total pain. That would also increase knowledge base, StackOverflow threads, etc. because the adoption rate would be faster. But I also understand this language can be used for more complicated mathematical proofs, theorem definitions, etc. But is it really necessary to have these super low-level features available when you want to build a more robust system specification?
