import BoardData
open Board4
def main : IO Unit := do
  for n in [17,19,21] do
    let edges := fun (l : List (Z × Z)) => l.map (fun e => [e.1,e.2])
    IO.println (reprStr [edges (allCuts n),edges (allAdds n), (switches n).map (fun s => [s.a,s.b,s.c,s.d])])
