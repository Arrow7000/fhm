import EPL.Surface.Run

/-!
# Front-end tests: the database

Whole programs that declare entities, through `runToString` as in
`EPL.Surface.Tests`: the value and its type, or the first error. Such a program
starts with a db `db0` that has no rows.
-/

namespace EPL.Surface.DbTests

open EPL.Surface

/-! ## Reading and writing -/

-- Empty db all.
#guard runToString
  "entity Person { name : List Char, age : Int }\ndb0.Person.count" ==
  "0 : Int"
-- Rows of db0.
#guard runToString
  "entity Person { name : List Char, age : Int }\ndb0.Person.all" ==
  "[] : List (Person v0)"
-- Chain order.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb d = persist (andThen (Person { name = \"a\", age = 1 }) (Person { name = \"b\", age = 2 })) db0\n(d.Person.map (\\p -> p.age), d.Person.map (\\p -> p.id))" ==
  "([1, 2], [0, 1]) : (List Int, List Int)"
-- Ids across.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet ids1 = db1.Person.map (\\p -> p.id)\nlet MkAnyDb db2 = persist (Person { name = \"B\", age = 1 }) db1\n(ids1, db2.Person.map (\\p -> p.id))" ==
  "([0], [0, 1]) : (List Int, List Int)"
-- Opt link.
#guard runToString
  "type Maybe a = Just a | Nothing\nentity P { n : Int, boss : Maybe P }\nlet MkAnyDb d1 = persist (P { n = 1, boss = Nothing }) db0\nlet MkAnyDb d2 = persist (d1.P.fold (P { n = 9, boss = Nothing }) (\\p d -> andThen d (P { n = 2, boss = Just p }))) d1\nd2.P.map (\\p -> match p.boss with\n  | Nothing -> 0\n  | Just b -> b.n)" ==
  "[0, 0, 1] : List Int"
-- Fold db arg.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet count2 {v} (db : Db v) : Int = db.Person.count + db.Person.count\ncount2 db0" ==
  "0 : Int"
-- Filter unapplied.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet f = db1.Person.filter\nlet g = f (\\p -> p.age < 50)\nmatch g with\n| [] -> 0\n| p :: _ -> p.age" ==
  "40 : Int"
-- Closure ok.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet names = \\u -> db1.Person.count\nnames ()" ==
  "1 : Int"
-- Links and changes.
#guard runToString
  "entity Person { name : List Char, age : Int }\nentity Car { name : List Char, owner : Person }\n\nlet MkAnyDb {v1} db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet addCars {v} (p : Person v) : Draft v = Car { name = \"Mini\", owner = p }\nlet drafts = db1.Person.fold (Person { name = \"Zed\", age = 1 }) (\\p d -> andThen d (addCars p))\nlet MkAnyDb {v2} db2 = persist drafts db1\nlet cars = db2.Car.map (\\c -> (c.name, c.owner.name))\nlet birthday {v} (p : Person v) = p.age := p.age + 1\nlet older = db2.Person.fold (Person { name = \"Tmp\", age = 0 }) (\\p d -> andThen d (birthday p))\nlet MkAnyDb db3 = persist older db2\n(cars, db3.Person.map (\\p -> (p.id, p.age)))" ==
  "([(\"Mini\", \"Ann\")], [(0, 41), (1, 2), (2, 0)]) : (List (List Char, List Char), List (Int, Int))"

/-! ## Which entity a shared column belongs to -/

-- Shared, row known.
#guard runToString
  "entity Person { name : List Char, age : Int }\nentity Car { name : List Char, owner : Person }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\ndb1.Person.map (\\p -> p.name)" ==
  "[\"Ann\"] : List (List Char)"
-- Shared, annotated.
#guard runToString
  "entity Person { name : List Char, age : Int }\nentity Car { name : List Char, owner : Person }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet f = \\(p : Person _) -> p.name\ndb1.Person.map f" ==
  "[\"Ann\"] : List (List Char)"
-- Shared, unknown.
#guard runToString
  "entity Person { name : List Char, age : Int }\nentity Car { name : List Char, owner : Person }\nlet f = \\p -> p.name\n1" ==
  "3:17: several entities have `name` (Person, Car), and the type of this row is not known here; annotate it, e.g. `(row : Person _)`"
-- Shared, no such.
#guard runToString
  "entity Person { name : List Char, age : Int }\nentity Car { name : List Char, owner : Person }\ntype Maybe a = Just a | Nothing\nlet f (m : Maybe Int) = m.name\n1" ==
  "4:25: a `Maybe Int` has no column `name`"

/-! ## Functions that take a db or a row -/

-- Fn no db.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f {v} (p : Person v) : Int = p.age\n1" ==
  "1 : Int"
-- Fn reads arrow.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f : {v} Person v ->{v} Int = \\p -> p.age\n1" ==
  "1 : Int"
-- Fn pure arrow.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f : {v} Person v ->{} Int = \\p -> p.age\n1" ==
  "2:39: this reads `v`, but there is no db for it here"
-- Persist own ann.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f {v} (db : !Db v) : AnyDb = persist (Person { name = \"x\", age = 1 }) db\nlet MkAnyDb d = f db0\nd.Person.count" ==
  "1 : Int"
-- Own lambda.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f = \\!db -> persist (Person { name = \"x\", age = 1 }) db\nlet MkAnyDb d = f db0\nd.Person.count" ==
  "1 : Int"
-- Affine any box.
#guard runToString
  "entity Person { name : List Char, age : Int }\ntype Res a = MkRes a AnyDb\nlet add !db = MkRes 5 (persist (Person { name = \"x\", age = 1 }) db)\nlet MkRes n (MkAnyDb d) = add db0\n(d.Person.count, n)" ==
  "(1, 5) : (Int, Int)"
-- Two versions annotated.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet getAge {v} (p : Person v) = p.age\nlet a = db1.Person.map getAge\nlet MkAnyDb db2 = persist (Person { name = \"B\", age = 1 }) db1\n(a, db2.Person.map getAge)" ==
  "([40], [40, 1]) : (List Int, List Int)"
-- Cb reads written.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f {v} (g : Person v ->{v} Int) (p : Person v) : Int = g p + p.age\nlet MkAnyDb d = persist (Person { name = \"x\", age = 4 }) db0\nd.Person.map (\\p -> f (\\q -> q.age) p)" ==
  "[8] : List Int"
-- Persist borrowed.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f {v} (db : Db v) = persist (Person { name = \"x\", age = 1 }) db\n1" ==
  "2:66: this function only borrows this db, so it cannot give it away (mark the parameter `!` to take it)"
-- Own ann lambda missing.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f : {v} !Db v -> AnyDb = \\db -> persist (Person { name = \"x\", age = 1 }) db\n1" ==
  "2:30: this function must take its `Db v` (`!`), since it is used where a function that takes its argument is expected; mark the parameter `!`"
-- Own int.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f (x : !Int) : Int = x\n1" ==
  "2:5: only a db can be taken with `!` or at a mode variable; `Int` can be copied"
-- Own no arrow.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet f : !Int = 1\n1" ==
  "2:14: expected `->`, found `=`"
-- Mode variable.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet apply {v} (f : Db v -> Int) (db : Db v) : Int = f db\nlet map {a b} (f : a -> b) (xs : List a) : List b =\n  match xs with\n  | [] -> []\n  | x :: rest -> f x :: map f rest\nlet save (age : Int) !db = persist (Person { name = \"S\", age = age }) db\nlet MkAnyDb db1 = save 3 db0\nlet n = apply (\\db -> db.Person.count) db1\nlet ages = map (\\(p : Person _) -> p.age) db1.Person.all\n(n, (ages, apply (\\(db : !Db _) -> 7) db1))" ==
  "(1, ([3], 7)) : (Int, (List Int, Int))"

/-! ## Stale reads, used-up dbs and mixed versions -/

-- Closure stale.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet names = \\u -> db1.Person.count\nlet MkAnyDb db2 = persist (Person { name = \"B\", age = 1 }) db1\nnames ()" ==
  "5:1: this reads through a db that has already been used up by now; read it before the write"
-- Time travel.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet ps = db1.Person.all\nlet MkAnyDb db2 = persist (Person { name = \"B\", age = 1 }) db1\ndb2.Person.map (\\q -> match ps with\n  | [] -> 0\n  | p :: _ -> p.age + q.age)" ==
  "7:23: this reads `v` through a db from outside the function, but the function already reads `v'`; a function reads at most one version"
-- Mix versions.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nlet ps = db1.Person.all\nlet MkAnyDb db2 = persist (Person { name = \"B\", age = 1 }) db1\nlet both = match ps with\n  | [] -> []\n  | p :: _ -> p :: db2.Person.all\n1" ==
  "7:20: type mismatch: expected `List (Person v')`, found `List (Person v)` (`v` is not `v'`)"
-- Escape.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\ndb1.Person.all" ==
  "3:1: this result has type `List (Person v)`, but the version in it only exists where its db was opened, so rows cannot be returned from there; return their columns instead"
-- Dup db.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet two {a} (x : a) : (a, a) = (x, x)\nlet z = two db0\n1" ==
  "3:9: a type variable cannot be `Db v0`: values of that type may only be used once"
-- Pair db.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet z = (db0, 1)\n1" ==
  "2:9: a type variable cannot be `Db v0`: values of that type may only be used once"
-- Stale row.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet people = db0.Person.all\nlet MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\nmatch people with\n| [] -> 0\n| p :: _ -> p.age" ==
  "6:13: this reads through a db that has already been used up by now; read it before the write"
-- Write twice.
#guard runToString
  "entity Person { name : List Char, age : Int }\nlet d = Person { name = \"Ann\", age = 40 }\nlet a = persist d db0\nlet b = persist d db0\n1" ==
  "4:19: this db has already been used up (given to a function that takes it)"

/-! ## A db field comes last

Otherwise `let f = MkRes (persist p db0)` would be a function that holds a db,
and `f 1` and `f 2` would both hold it. -/

#guard runToString
  "entity P { n : Int }\ntype Res a = MkRes AnyDb a\n1" ==
  "2:20: this field holds a db, so it must be the last field of `MkRes`: otherwise `MkRes` with \
    only this field would be a function that holds a db, and functions may be called twice"
-- One used through two names is used twice.
#guard runToString
  "entity P { n : Int }\ntype Res a = MkRes a AnyDb\nlet r = MkRes 1 (persist (P { n = 1 }) db0)\nlet MkRes _ (MkAnyDb a) = r\nlet MkRes _ (MkAnyDb b) = r\nb.P.count" ==
  "5:27: this db has already been used up (given to a function that takes it)"

/-! ## Recursive definitions read only inside functions

A recursive definition is worked out again at every recursive use. If that
could read, a use after a write would read stale data, and its type would not
say so. -/

-- `f`'s type would be `Int -> Int`, but `f 3` would count `d1`'s rows again.
#guard runToString
  "entity P { n : Int }\nlet MkAnyDb d1 = persist (P { n = 1 }) db0\nlet f =\n  let c = d1.P.count\n  in \\x -> if x < 1 then c else f (x - 1)\nlet MkAnyDb d2 = persist (P { n = 2 }) d1\nf 3" ==
  "4:11: this reads `v` while a recursive definition is being worked out, so every recursive \
    use would read again, even after a write; read inside a function, or before the definition"
-- `p` is a row of `d1`, which is used up.
#guard runToString
  "entity P { n : Int }\nlet MkAnyDb d1 = persist (P { n = 1 }) db0\nlet ps = d1.P.all\nlet MkAnyDb d2 = persist (P { n = 2 }) d1\nmatch ps with\n| [] -> 0\n| p :: _ -> let c = if 0 < 1 then p.n else c in c" ==
  "7:35: this reads `v'` while a recursive definition is being worked out, so every recursive \
    use would read again, even after a write; read inside a function, or before the definition"
-- Reading inside the function, or before the definition, is fine.
#guard runToString
  "entity P { n : Int }\nlet MkAnyDb d1 = persist (P { n = 1 }) db0\nlet c = d1.P.count\nlet f x = if x < 1 then c else f (x - 1)\nlet g x = if x < 1 then d1.P.count else g (x - 1)\nf 3 + g 3" ==
  "2 : Int"

/-! ## Definitions without a signature work at every version

`EPL.Surface.Generalise`: the signature they get is shown by `bindingTypes`
below. -/

/-- `defs`, then `before` at a db with Ann (40), a write, and `after` at a db
that has B (1) too. -/
def twice (defs before after : String) : String :=
  "entity Person { name : List Char, age : Int }\n" ++
  "let MkAnyDb db1 = persist (Person { name = \"Ann\", age = 40 }) db0\n" ++ defs ++
  "\nlet a = " ++ before ++
  "\nlet MkAnyDb db2 = persist (Person { name = \"B\", age = 1 }) db1\n(a, " ++ after ++ ")"

-- A reader, as a lambda and with a parameter.
#guard runToString (twice "let getAge = \\p -> p.age"
  "db1.Person.map getAge" "db2.Person.map getAge") == "([40], [40, 1]) : (List Int, List Int)"
#guard runToString (twice "let getAge p = p.age"
  "db1.Person.map getAge" "db2.Person.map getAge") == "([40], [40, 1]) : (List Int, List Int)"
-- Of a db, of a list, recursive, and as a fold's callback.
#guard runToString (twice "let size db = db.Person.count" "size db1" "size db2") ==
  "(1, 2) : (Int, Int)"
#guard runToString (twice
  "let ages ps = match ps with\n  | [] -> 0\n  | p :: rest -> p.age + ages rest"
  "ages db1.Person.all" "ages db2.Person.all") == "(40, 41) : (Int, Int)"
#guard runToString (twice "let step p sum = p.age + sum"
  "db1.Person.fold 0 step" "db2.Person.fold 0 step") == "(40, 41) : (Int, Int)"
-- A partial annotation, and a callback that reads what the function reads.
#guard runToString (twice "let older (p : Person _) = p.age + 1"
  "db1.Person.map older" "db2.Person.map older") == "([41], [41, 2]) : (List Int, List Int)"
#guard runToString (twice "let both f p = p.age + f p\nlet getAge p = p.age"
  "db1.Person.map (both getAge)" "db2.Person.map (both getAge)") ==
  "([80], [80, 2]) : (List Int, List Int)"
-- Definitions inside a definition, which use its row.
#guard runToString (twice
  "let sum p =\n  let with_ q = q.age + p.age\n      get = \\q -> q.age\n  in with_ p + get p"
  "db1.Person.map sum" "db2.Person.map sum") == "([120], [120, 3]) : (List Int, List Int)"
-- A data type's parameter can be a version.
#guard runToString (twice
  "type Team v = MkTeam (List (Person v))\nlet size t = match t with | MkTeam ps -> 1"
  "size (MkTeam db1.Person.all)" "size (MkTeam db2.Person.all)") == "(1, 1) : (Int, Int)"
-- An ordinary type is not generalised without `{a}`: `f`'s argument could be anything.
#guard runToString (twice "let call f x = 1 + f x\nlet getAge p = p.age"
  "db1.Person.map (call getAge)" "db2.Person.map (call getAge)") ==
  "7:5: type mismatch: expected `Person v ->{v} (?45 -> ?45) ->{v} ?45 -> ?45`, found \
    `Person v' -> (List Int -> ?56) -> List Int -> ?56` (`v'` is not `v`)"
-- The callback borrows, so the db can be used twice; with the signature that
-- shares a mode variable it could not, so the function keeps one type.
#guard runToString (twice "let use f db = db.Person.count + (f db + f db)"
  "use (\\d -> d.Person.count) db1" "0") == "(3, 0) : (Int, Int)"
-- Errors are the definition's own.
#guard runToString (twice "let f p = p.age + 'c'" "1" "2") ==
  "3:19: type mismatch: expected `Int`, found `Char`"

/-! ## Declarations, rows and columns: errors -/

-- Missing col.
#guard runToString
  "entity Person { name : List Char, age : Int }\nPerson { name = \"x\" }" ==
  "2:1: this `Person` has no value for `age`"
-- Extra col.
#guard runToString
  "entity Person { name : List Char, age : Int }\nPerson { name = \"x\", age = 1, z = 2 }" ==
  "2:31: `Person` has no column `z`"
-- Dup col.
#guard runToString
  "entity Person { name : List Char, age : Int }\nPerson { name = \"x\", name = \"y\", age = 1 }" ==
  "2:1: column `name` is given twice"
-- Dup col decl.
#guard runToString
  "entity P { a : Int, a : Int }\n1" ==
  "1:21: column `a` is given twice"
-- Id col.
#guard runToString
  "entity P { id : Int }\n1" ==
  "1:12: every row has an `id` already, which cannot be declared or changed"
-- Assign id.
#guard runToString
  "entity Person { name : List Char, age : Int }\n\\(p : Person v0) -> p.id := 1" ==
  "2:23: every row has an `id` already, which cannot be declared or changed"
-- Affine col.
#guard runToString
  "entity P { d : AnyDb }\n1" ==
  "1:16: column `d` cannot hold a db"
-- Fun col.
#guard runToString
  "entity P { f : Int -> Int }\n1" ==
  "1:16: column `f` cannot hold a function"
-- A function inside a data type, however deep.
#guard runToString
  "type Box = MkBox (Int -> Int)\ntype L a = N | C a (L a)\nentity P { ok : L Int, f : L Box }\n1" ==
  "3:28: column `f` cannot be stored: values of its type can hold a function, a draft or a \
    value of a hidden type"
-- Unknown col.
#guard runToString
  "entity Person { name : List Char, age : Int }\n\\p -> p.foo" ==
  "2:9: no entity has a column `foo`"
-- Unknown query.
#guard runToString
  "entity Person { name : List Char, age : Int }\ndb0.Person.find" ==
  "2:12: unknown query `find`: there are `fold`, `all`, `count`, `filter` and `map`"
-- Unknown entity.
#guard runToString
  "entity Person { name : List Char, age : Int }\ndb0.Car.all" ==
  "2:5: `Car` is not an entity type"
-- Record of data.
#guard runToString
  "type Maybe a = Just a | Nothing\nMaybe { a = 1 }" ==
  "2:1: `Maybe` is not an entity type"
-- Bad assign.
#guard runToString
  "entity Person { name : List Char, age : Int }\n1 := 2" ==
  "2:3: only a column can be changed: write `row.column := value`"
-- Missing method.
#guard runToString
  "entity Person { name : List Char, age : Int }\ndb0.Person" ==
  "2:11: expected `.`, found the end of the input"
-- Dup type.
#guard runToString
  "entity Person { name : List Char, age : Int }\ntype Person = A\n1" ==
  "1:1: type `Person` is already declared"
-- No db.
#guard runToString
  "db0" ==
  "1:1: unbound variable `db0`"
-- No persist.
#guard runToString
  "persist" ==
  "1:1: unbound variable `persist`"

/-! ## Types as `epl run` prints them -/

/-- The top-level bindings' types. -/
def bindingTypes (source : String) : List String :=
  match checkWithTypes source with
  | .ok (lowering, _, types) =>
      (lowering.bindingTypes (lowering.symbols types)).map fun (name, ty) => s!"{name} : {ty}"
  | .error error => [error.render]

-- In a program with a db, a callback may read (`e`), and an unmarked db is
-- taken the way the callback takes it (`m`).
#guard bindingTypes
  "entity P { n : Int }\nlet apply {v} (f : Db v -> Int) (db : Db v) : Int = f db\nlet get {v} (p : P v) = p.n\nlet inc {v} (p : P v) = p.n := 1\nlet two (x : Int) : Int = 2\n1" ==
  ["apply : {v} (!m Db v ->{e} Int) -> !m Db v ->{e} Int", "get : {v} P v ->{v} Int",
   "inc : {v} P v -> Draft v", "two : Int -> Int"]

-- Definitions without a signature: versions are generalised, and an effect
-- that nothing constrains (`inc`'s) is not shown.
#guard bindingTypes
  "entity P { n : Int }\nlet get p = p.n\nlet inc x = x + 1\nlet save !db = persist (P { n = 1 }) db\nlet same p q = p.n < q.n\nlet use f (p : P _) = 1 + f p\nlet via f db = db.P.count + f db\n1" ==
  ["get : {v} P v ->{v} Int", "inc : Int -> Int", "save : {v} !Db v -> AnyDb",
   "same : {v} P v -> P v ->{v} Bool", "use : {v} (P v ->{e} Int) -> P v ->{e} Int",
   "via : {v} (!m Db v ->{e} Int) -> !m Db v ->{e} Int"]

/-- The rows left in the db. -/
def tables (source : String) : List String :=
  match run source with
  | .ok result => showTables result.lowering.globals result.store
  | .error error => [error.render]

#guard tables
  "entity P { n : Int, s : List Char }\nlet MkAnyDb a = persist (P { s = \"x\", n = 1 }) db0\nlet MkAnyDb b = persist (a.P.fold (P { n = 5, s = \"y\" }) (\\p d -> andThen d (p.n := 7))) a\n1" ==
  ["P#0 { n = 7, s = \"x\" }", "P#1 { n = 5, s = \"y\" }"]

end EPL.Surface.DbTests
