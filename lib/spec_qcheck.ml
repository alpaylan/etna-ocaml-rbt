open Impl
open Spec
open QCheck2
open QCheck2.Test
open QCheck2.Gen
open Printers

type test_result = {
  generated : int; (* Number of tests generated *)
  discards : int; (* Number of precondition discards *)
  passed : bool; (* Whether the test passed *)
  elapsed_s : float; (* Time taken for the test in microseconds *)
  counterexample : string option; (* The last falsified case, printed like rbt-sampler prints one *)
}

(** The pred_* functions are the properties' cores, shared with the
    `test` runner (rbt-replay) that replays recorded counterexamples:
    None = the precondition (the is_rbt guards) failed, so the case
    counts as discarded, Some b = the check's verdict on a case that
    satisfied its precondition. *)

(** -- Validity properties *)
let pred_InsertValid (t, k, v) =
  if is_rbt t then Some (is_rbt (insert k v t)) else None

let pred_DeleteValid (t, k) =
  if is_rbt t then
    Some
      (match delete k t with
      | None -> false
      | Some t' -> is_rbt t')
  else None

(** -- Postcondition properties *)
let pred_InsertPost (t, k, k', v) =
  if is_rbt t then
    Some (find k' (insert k v t) = if k = k' then Some v else find k' t)
  else None

let pred_DeletePost (t, k, k') =
  if is_rbt t then
    Some
      (match delete k t with
      | None -> false
      | Some t' -> find k' t' = if k = k' then None else find k' t)
  else None

(** -- Model-based properties *)
let pred_InsertModel (t, k, v) =
  if is_rbt t then
    Some (to_list (insert k v t) = l_insert (k, v) (delete_key k (to_list t)))
  else None

let pred_DeleteModel (t, k) =
  if is_rbt t then
    Some
      (match delete k t with
      | None -> false
      | Some t' -> to_list t' = delete_key k (to_list t))
  else None

(** Metamorphic properties *)
let pred_InsertInsert (t, k, k', v, v') =
  if is_rbt t then
    Some
      (to_list (insert k v (insert k' v' t))
      = to_list (if k = k' then insert k v t else insert k' v' (insert k v t)))
  else None

let pred_InsertDelete (t, k, k', v) =
  if is_rbt t then
    Some
      (match delete k' t with
      | None -> false
      | Some t' ->
          match delete k' (insert k v t) with
          | None -> false
          | Some t'' ->
              to_list (insert k v t')
              = to_list (if k = k' then insert k v t else t''))
  else None

let pred_DeleteInsert (t, k, k', v) =
  if is_rbt t then
    Some
      (match delete k (insert k' v t) with
      | None -> false
      | Some t' ->
          match delete k t with
          | None -> false
          | Some t'' ->
              let t''' = insert k' v t'' in
              to_list t' = to_list (if k = k' then t'' else t'''))
  else None

let pred_DeleteDelete (t, k, k') =
  if is_rbt t then
    Some (delete k =<< delete k' t =~= (delete k' =<< delete k t))
  else None

(** Turn a pred_* into a QCheck2 property: a failed precondition becomes
    a QCheck2 assumption, so the case is discarded rather than failed. *)
let of_pred f x =
  match f x with
  | None -> assume false; true
  | Some b -> b

(** All these properties are generalized on the specific QCheck generator *)
let make ~name gen f ~print ~seed =
  let start_time = ref 0. in
  let end_time = ref 0. in
  fun () ->
    (* The counterexample is the last falsified case: QCheck2 shrinks by
       re-running the property on ever-smaller inputs, so the last one
       that failed is the shrunk case. It is printed exactly the way
       rbt-sampler prints a case, so rbt-replay can read it back. *)
    let cex = ref None in
    let f x =
      match f x with
      | r ->
          if not r then cex := Some (print x);
          r
      | exception e ->
          cex := Some (print x);
          raise e
    in
    (make_cell ~name ~count:10000000 gen f |> fun c ->
     start_time := Unix.gettimeofday ();
     check_cell c ~rand:(Random.State.make [| seed |]))
    |> fun result ->
    end_time := Unix.gettimeofday ();
    let elapsed_s = !end_time -. !start_time in
    let open QCheck2.TestResult in
    {
      generated = get_count_gen result;
      discards = get_count_gen result - get_count result;
      passed = is_success result;
      elapsed_s;
      counterexample = !cex;
    }

let int = nat_small

(** -- Invariants *)

(** -- Validity properties *)
let prop_Q_InsertValid gen seed =
  make ~name:"Q_InsertValid" (tup3 gen int int) (of_pred pred_InsertValid)
    ~print:(p3 (tree, pint, pint))
    ~seed

let prop_Q_DeleteValid gen seed =
  make ~name:"Q_DeleteValid" (tup2 gen int) (of_pred pred_DeleteValid)
    ~print:(p2 (tree, pint))
    ~seed

(** -- Postcondition properties *)
let prop_Q_InsertPost gen seed =
  make ~name:"Q_InsertPost" (tup4 gen int int int) (of_pred pred_InsertPost)
    ~print:(p4 (tree, pint, pint, pint))
    ~seed

let prop_Q_DeletePost gen seed =
  make ~name:"Q_DeletePost" (tup3 gen int int) (of_pred pred_DeletePost)
    ~print:(p3 (tree, pint, pint))
    ~seed

(** -- Model-based properties *)
let prop_Q_InsertModel gen seed =
  make ~name:"Q_InsertModel" (tup3 gen int int) (of_pred pred_InsertModel)
    ~print:(p3 (tree, pint, pint))
    ~seed

let prop_Q_DeleteModel gen seed =
  make ~name:"Q_DeleteModel" (tup2 gen int) (of_pred pred_DeleteModel)
    ~print:(p2 (tree, pint))
    ~seed

(** Metamorphic properties *)
let prop_Q_InsertInsert gen seed =
  make ~name:"Q_InsertInsert" (tup5 gen int int int int)
    (of_pred pred_InsertInsert)
    ~print:(p5 (tree, pint, pint, pint, pint))
    ~seed

let prop_Q_InsertDelete gen seed =
  make ~name:"Q_InsertDelete" (tup4 gen int int int) (of_pred pred_InsertDelete)
    ~print:(p4 (tree, pint, pint, pint))
    ~seed

let prop_Q_DeleteInsert gen seed =
  make ~name:"Q_DeleteInsert" (tup4 gen int int int) (of_pred pred_DeleteInsert)
    ~print:(p4 (tree, pint, pint, pint))
    ~seed

let prop_Q_DeleteDelete gen seed =
  make ~name:"Q_DeleteDelete" (tup3 gen int int) (of_pred pred_DeleteDelete)
    ~print:(p3 (tree, pint, pint))
    ~seed
