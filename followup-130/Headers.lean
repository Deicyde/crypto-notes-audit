import Lean.Elab.Import

/- Parse module headers only. No imports from the audited projects are executed. -/
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    let (mods, _, messages) ← Lean.Elab.parseImports (← IO.FS.readFile path) path
    if messages.hasErrors then throw (IO.userError s!"bad header in {path}")
    IO.println <| String.intercalate "\t" <| path :: (mods.toList.map (fun m => m.module.toString))
