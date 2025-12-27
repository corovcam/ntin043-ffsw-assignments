# Zoo Management System

## Task 1 – Schema & OCL Constraints

### Zoo Class Diagram

[Zoo Class Diagram](zoo.svg)

### Feeding Activity Diagram

[Feeding Activity Diagram](activity.svg)

### OCL Constraints

**Constraint: Exhibit Overcrowding**
*The number of animals housed in an exhibit must not exceed its maximum capacity.*

```ocl
context Exhibit
inv MaxCapacityRespect:
    self.houses->size() <= self.maxCapacity
```

**Constraint: Venomous Animal Handling**
*If an Exhibit houses a Reptile that is venomous, all assigned Caretakers must have the rank of "Senior".*

```ocl
context Exhibit
inv VenomousSafetyProtocol:
    self.houses->select(a | a.oclIsKindOf(Reptile))
               ->select(r | r.oclAsType(Reptile).isVenomous)
               ->notEmpty() 
    implies 
    self.maintains->forAll(c | c.rank = 'Senior')
```

**Constraint: Feeding Stock Verification**
*You cannot log a feeding event if the amount required exceeds the available quantity in the Inventory Item.*

```ocl
context FeedingLog
inv SufficientStock:
    self.consumes.quantity >= self.amountKg
```

**Constraint: Stock Decrement (Post-condition)**
*After a FeedingLog is created, the linked InventoryItem's quantity must decrease.*

```ocl
context FeedingLog::create(c: Caretaker, a: Animal, i: InventoryItem, amountKg: Real)
pre AmountPositive:
    amountKg > 0
pre StockExists:
    i.quantity >= amountKg
post StockUpdated:
    i.quantity = i.quantity@pre - amountKg
```

**Constraint: Ticket Validity**
*A visitor's entry time must be on or before the ticket's validity date.*

```ocl
context Visitor
inv EntryWithinValidity:
    self.entryTime <= self.holds.validityTime
```

**Constraint: Unique IDs**
*Every Animal in the zoo must have a unique ID number.*

```ocl
context Animal
inv UniqueAnimalID:
    Animal.allInstances()->forAll(a1, a2 | a1 <> a2 implies a1.id <> a2.id)
```

## Task 2: Documentation

**Key Design Decisions:**

1. **Modular Architecture:** I organized the system into three packages (`Zoo Assets`, `Services`, `Management & Logistics`). This decision separates biological concerns from customer service and logistic operations, making the model maintainable and scalable.
2. **Polymorphism:**
   * **Animals:** I used an abstract `Animal` class with specific subclasses (`Mammal`, `Reptile`, etc.). These subclasses can be further specialized (e.g., `Dolphin` under `Mammal`), allowing for future expansion.
   * **Facilities:** The abstract `Facility` class unifies `Restaurant` and `ServiceKiosk`. This simplifies staff assignment and inventory management (restaurants need food stock, kiosks need merchandise, each have to bought through `Management & Logistics` layer).
3. **Event Logging:** The `FeedingLog` class uses ternary relationship between `Caretaker`, `Animal`, and `InventoryItem`. This allows us to store historical data (timestamp, exact amount fed) and link it directly to caretaker, animal, and inventory consumption.
4. **Integrated Logistics:** The supply chain is explicitly modeled. `SupplyOrder` triggers an `Invoice`, and `InventoryItem` acts as the bridge between "Zoo Assets" (what animals eat) and "Services" (what visitors buy). This unified inventory reduces duplication in the database schema.


## Task 3: Validation

1. **UML Model Validation:** Using tools like PlantUML's parser or Mermaid to check for syntax errors, disconnected classes, or invalid relationship directions (the official UML specification is not really enforced).
2. **OCL Constraints Validation:** Tools like USE (UML-based Specification Environment) can load the class model and the OCL constraints. I allows generate instances of the classes to simulate scenarios and verify that the constraints hold true.

## Task 4: Evaluation of the Model

* **Level of Abstraction:**
  The model ignores low-level functionalities, such as individual cleaning schedules, employee shifts, or specific "Food" subclasses (using a generic `InventoryItem` instead). This makes it a high-level architectural view.
* **Level of Approximation:**
  * *Over-specified:* 
    * The relationship between `SupplyOrder` and `Invoice` is strictly 1-to-1. In reality, multiple orders might be grouped into a single monthly invoice.
    * I defined one `Guide` per `Show` for simplicity.
  * *Under-specified:* 
    * The `Facility` to `InventoryItem` relationship is "0..* to 0..*". This means any facility can technically sell any item, relying on external application logic to prevent this.
    * The individual `Personnel`'s working hours and shifts are not modeled. This means e.g. if some animal requires `Caretaker` who is currently off-duty, the animal won't be fed.
* **Ambiguity vs. Precision:**
  The UML provides a good structure, but without OCL (which is largely unused in many UML class diagrams of systems found in practice), it remains ambiguous in key areas. For example, the Class Diagram implies `Exhibit` houses `Animals`, but it doesn't explicitly prevent placing a whale in the reptile house. OCL constraints would be required to enforce "Environment Compatibility."
* **Completeness:**
  The model covers all major domains requested (Animals, Visitors, Logistics, Personnel). However, it lacks more of a **"Maintenance"** aspect, e.g. there is no entity tracking the repair state of an `Exhibit` (e.g., "Broken Fence").


## Task 5: Opinion

I’m actually a big fan of UML. It acts like a universal language that bridges the gap between developers and business stakeholders perfectly. Because it's so visual and widely adopted, you can just sketch ideas and everyone understands it without needing a manual. On the other hand, I find it hard to recommend OCL. While it is powerful for defining strict rules, it suffers from poor adoption and a lack of modern tools. But honestly, I would really like if OCL was more adopted, because it adds a layer of precision that UML alone lacks.
