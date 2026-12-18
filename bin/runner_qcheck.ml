let print_result (r : Rbt.Spec_qcheck.test_result) =
  let status = if r.passed then "Finished" else "Failed" in
  let elapsed_us = int_of_float (r.elapsed_s *. 1_000_000.) in
  (* The counterexample is exactly one case in rbt-sampler's format, so
     the `test` runner (rbt-replay) can read it back. *)
  let counterexample =
    match r.counterexample with
    | None -> ""
    | Some cex -> Printf.sprintf ",\"counterexample\":\"%s\"" (String.escaped cex)
  in
  (* One JSON object on one line: etna reads each stdout line as a
     result line, so a pretty-printed object spanning several lines
     would never be read. *)
  Printf.printf
    "{\"status\":\"%s\",\"tests\":%d,\"discards\":%d,\"time\":\"%dus\"%s}\n"
    status r.generated r.discards elapsed_us counterexample;
  flush stdout

let run
    ~prop:
      (make_test :
        Rbt.Impl.rbt QCheck2.Gen.t -> int -> unit -> Rbt.Spec_qcheck.test_result)
    ~(gen : Rbt.Impl.rbt QCheck2.Gen.t)
    ~(seed: int) : unit =
  make_test gen seed () |> print_result
