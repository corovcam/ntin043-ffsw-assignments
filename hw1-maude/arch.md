
# AUTOCARS – Documentation, Scenarios, Evaluation, Opinion

This document describes the Maude specification `AUTOCARS` and the test module `AUTOCARS-TESTS` for tasks 2–5.

---

## Task 2 – Key Design Decisions and High-Level Design

### Overall architecture

The model is an object-oriented, message-passing system:

- **Objects (classes)**  
  - `Car` – main vehicle abstraction, links all subsystems and stores kinematic state.  
  - `SensorHub` – bundle of raw sensor readings (GPS, speed, camera, lidar, radar).  
  - `Perception` – black-box interpreting sensor data into `Event`.  
  - `Control` – transforms `Event` + traffic light info into an `Action`.  
  - `Engine`, `Brake`, `Wheel` – simplified actuators.  
  - `TrafficLight` – environment element with `color : Light`.  
  - `World` – environment driver producing periodic `tick` messages.

- **Messages (protocol)**  
  - Time/loop: `tick`, `sample`.  
  - Perception: `sense`.  
  - Decision: `decide`.  
  - Command: `cmd`, `setThrottle`, `setBrake`, `setWheel`.  
  - V2V: `v2vHazardAtSpeed`.  
  - Infrastructure: `queryLight`, `replyLight`.

System behavior is expressed by rewrite rules over configurations of objects and messages.

### Sensor and perception design

- Each car has one `SensorHub` with raw integers:
  - `gps`, `spd`, `cam`, `lidar`, `radar`.
- On `tick(SH)` the hub sends `sample(SH)`.
- Rule `route-sample`:
  - Finds the `Car` owning `SH`.
  - Uses `perceiveEvent(Gps, Vspd, Cam, Ld, Rd, Ln, Gap)` to produce one abstract `Event`.
  - Sends `sense(Prc, Event)` to that car’s `Perception`.

`perceiveEvent` models the “input processing subsystem” as a pure function, with simple priority:

1. `obstacleAt_(Ld)` if `lidar` sees obstacle within `safeGap`.
2. `carAheadAtSpeed_(Rd)` if radar sees a lead car within `safeGap`.
3. `pedAt_(Cam)` if camera sees pedestrian within `safeGap`.
4. Otherwise `laneOK(Ln)`.

No internal perception algorithm is modeled; only its external behavior.

### Perception → Control → Car pipeline

- `Perception` stores `last : Event` and `ctrl : Oid`.
- `sense(Prc, Evt)`:
  - Updates `last` to `Evt`.
  - Sends `decide(Ctl)` to the associated `Control`.

`Control` uses the last event to set `desired : Action`:

- `obstacleAt_(D)`:
  - `D <= 2` → `HardBrake`.
  - else → `Brake`.
- `pedAt_(D)`:
  - `D <= 1` → `Stop`.
  - else → `HardBrake`.
- `carAheadAtSpeed_(Vf)`:
  - `Vf < 0` → `Brake`.
  - `0 ≤ Vf < 10` → `Brake`.
  - `Vf ≥ 10` → `Keep`.
- `laneOK(Ln)` → `Keep`.
- `replyLight(Ctl, Red)` → `Stop` (traffic-light override).

Rule `control-issue` then sends `cmd(Car, desired)` to the `Car`.

### Car and actuator behavior

`Car` fields:

- Subsystem ids: `eng`, `brk`, `whl`, `sens`, `ctrl`, `perc`.
- State: `pos : Int`, `speed : Int`, `lane : Int`, `safeGap : Int`.

`cmd` rules:

- Update `speed` and `pos` using simple discrete steps (1D position).
- Emit actuator commands as needed (e.g., `setThrottle`, `setBrake`, `setWheel`).

Examples:

- `Accelerate`: `speed := V + 2`, `pos := X + (V + 2)`, `setThrottle(70)`.
- `Brake`: `speed := max(0, V - 3)`, `pos := X + max(0, V - 3)`, `setBrake(50)`.
- `HardBrake`: `speed := max(0, V - 8)`, `setBrake(100)`.
- `Stop`: `speed := 0`.

Engine, brake, and wheel rules clamp internal values (`throttle`, `pressure`, `angle`) to valid ranges.

### V2V and traffic light interaction

- **V2V**: `v2vHazardAtSpeed(O, Vh)`:
  - Immediately sets the destination car’s `Control.desired` to `HardBrake` (for low `Vh`) or `Brake`.
- **TrafficLight**:
  - `World` periodically issues `queryLight(ctrlA)` and `queryLight(ctrlB)`.
  - `TrafficLight` replies with `replyLight(CtrlId, Col)`.
  - `Control` maps `replyLight(_, Red)` to `Stop`.

This yields a minimal but explicit protocol between cars and infrastructure.

---

## Task 3 – Test Cases and Scenarios

All scenarios are defined in `AUTOCARS-TESTS`.

### 3.1 Base scenario – normal driving

**Term:** `demo1`  

Two cars in lane 1, green light:

- `carA`: `pos = 0`, `speed = 12`, `safeGap = 8`.
- `carB`: `pos = 30`, `speed = 8`, `safeGap = 6`.
- `light1.color = Green`.

Intended behavior:

- No obstacles → `perceiveEvent` tends to `laneOK`.
- `Control.desired = Keep`.
- Cars move forward with constant speed.

Example:

```maude
rew [6] in AUTOCARS-TESTS : demo1 .
```

---

### 3.2 Obstacle ahead of Car A

**Helper:** `setLidarA(D)` overrides `sensA.lidar := D`.
**Scenario:** `obstacleScenarioA = demo1 setLidarA(5)`.

Real-world analogue: static obstacle 5 m ahead.

Expected behavior:

* `perceiveEvent` under these values ⇒ `obstacleAt_(5)`.
* `Control` chooses `Brake` / `HardBrake` (depending on distance thresholds).
* Speed of Car A decreases from 12 to ≤ 9 after some steps.

Example check:

```maude
search [1] in AUTOCARS-TESTS :
  obstacleScenarioA
  =>* Cfg:Configuration
      < carA : Car | speed : V:Int, Atts:AttributeSet >
  such that V:Int <= 9 .
```

---

### 3.3 Pedestrian in front of Car A

**Helper:** `setPedA(D)` sets camera distance and large lidar/radar.
**Scenario:** `pedestrianScenarioA = demo1 setPedA(2)`.

Real-world analogue: pedestrian appears 2 m in front of Car A.

Expected behavior:

* `perceiveEvent` ⇒ `pedAt_(2)`.
* `Control.desired` for `ctrlA` becomes `HardBrake` (`D > 1`) or `Stop` (`D <= 1`).

Example check:

```maude
search [1] in AUTOCARS-TESTS :
  pedestrianScenarioA
  =>* Cfg:Configuration
      < ctrlA : Control | desired : HardBrake > .
```

(Using `setPedA(1)` you can test `desired : Stop`.)

---

### 3.4 Red traffic light

**Helper:** `setRed` sets `light1.color := Red`.
**Scenario:** `redLightScenarioA = demo1 setRed`.

Real-world analogue: red light ahead for Car A.

Expected behavior:

* `World` triggers `queryLight(ctrlA)`.
* `TrafficLight` answers `replyLight(ctrlA, Red)`.
* Rule `decide-light` sets `Control.desired = Stop`.

Example check:

```maude
search [1] in AUTOCARS-TESTS :
  redLightScenarioA
  =>* Cfg:Configuration
      < ctrlA : Control | desired : Stop > .
```

---

### 3.5 V2V hazard advisory for Car B

**Scenario:** `v2vHazardAtSpeedScenarioB = demo1 v2vHazardAtSpeed(carB, 3)`.

Real-world analogue: a cooperative car or infrastructure warns Car B about a hazard requiring immediate deceleration.

Expected behavior:

* Rule `v2v-hazard` sets `Control.desired` for `ctrlB` to `HardBrake` (low speed threshold).

Example check:

```maude
search [1] in AUTOCARS-TESTS :
  v2vHazardAtSpeedScenarioB
  =>* Cfg:Configuration
      < ctrlB : Control | desired : HardBrake > .
```

---

## Task 4 – Evaluation of the Model

### 4.1 Level of abstraction

* **High-level abstraction**:

  * Continuous physics, detailed vehicle dynamics, and sensor signal processing are not modeled.
  * We operate on integers representing distances, speeds, and simple thresholds.
* Focus is on:

  * Component structure (sensors, perception, control, actuators).
  * Message protocols and decision logic.
  * Basic 1D movement with discrete steps.

### 4.2 Over- vs. under-specification

* **Over-specification**:

  * Control policy is deterministic; each event yields exactly one action.
  * Priorities in `perceiveEvent` are fixed (obstacle > lead car > pedestrian > lane OK).
* **Under-specification**:

  * No sensor noise, failure, or uncertainty.
  * V2V and traffic-light behavior are very simple, no delays or losses.
  * No explicit collision detection or lane-change strategy.

Net effect: good for verifying high-level behavior and protocols, but too restrictive to cover all acceptable implementations and too permissive to guarantee physical safety.

### 4.3 Ambiguity vs. precision

* **Precise**:

  * Message signatures and class attributes define clear interfaces.
  * Rules specify exact conditions and resulting actions.
* **Ambiguous**:

  * Units (meters, seconds, km/h) for integers are informal.
  * The meaning of relative speed `Vf` is not formally tied to positions.

The specification is formally precise in its own semantic world but intentionally abstract about physical interpretation.

### 4.4 Completeness of scenarios

Covered:

* Normal lane keeping.
* Obstacle avoidance.
* Pedestrian handling.
* Traffic light compliance.
* Simple V2V hazard advisory.

Not covered:

* Multi-lane highway behavior (overtaking, merging).
* Complex intersections and priority rules.
* Faults in sensors/communication.
* Arbitrary many cars and lights without rule restructuring.

For a single-lane road with basic interactions, the model is reasonably complete.

---

## Task 5 – Opinion on Language, Tool, and Methodology

### 5.1 Usefulness of Maude and algebraic specification

* **Strengths**:

  * Good fit for distributed, event-driven systems (objects + messages).
  * Executable specification: same model can be simulated and inspected.
  * Easy to formalize protocols and decision logic, and then verify properties via `search` or model checking.

* **Weaknesses**:

  * Not designed for detailed numeric control or continuous-time dynamics.
  * Requires abstraction of ML-based perception or complex planners into simple rules.

### 5.2 Practical applicability with IDE support

With strong IDE support (syntax highlighting, trace visualization, model checking integration), this approach is realistically usable for:

1. **Early design validation**

   * Explore different architectures and policies before implementation.
   * Check invariants such as “on red, car eventually stops”.

2. **Requirements and consistency checking**

   * Turn safety requirements into formal properties.
   * Detect inconsistencies, missing cases, or unexpected interactions in requirements.

3. **Executable documentation**

   * Serve as a precise, runnable description of system behavior.
   * Provide test traces that can be reused as part of implementation test suites.

### 5.3 Limitations

* There remains a gap between this high-level model and production code: physical details, non-functional constraints, and complex algorithms are not represented.
* State explosion can occur for large models, so careful abstraction is needed.

Overall, with good tool support, the methodology is suitable for high-level design, protocol validation, and requirement capture for complex systems like autonomous vehicles, but not as a direct replacement for detailed simulation or implementation.
