import Lean

/- Parse a declaration through its type. The caller provides a placeholder for
   the body. No paper is imported and no declaration is elaborated. -/
open Lean Elab

def classify (env : Environment) (src : String) : IO String := do
  let .ok command := Parser.runParserCategory env `command src
    | throw (IO.userError "Could not parse declaration header")
  match command with
  | `(command| theorem $id:declId : $t:ident := _) =>
    return s!"theorem\t{id.raw[0].getId}\t{t.getId}"
  | `(command| def $id:declId : Prop := _) =>
    return s!"def\t{id.raw[0].getId}\tProp"
  | _ => return "different signature"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init}] {}
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    IO.println (← classify env line)
