(* CTL7_Base.v — Shared BB(7) Two-Sided MitM-CTL framework built on ccz181078/busycoq PR #126 *)
From BusyCoq Require Export CTL72.

Definition sym_id (x : Sym) : Uint63.int :=
  match x with
  | S0 => int0
  | S1 => int1
  end.

Definition n_sym : Uint63.int := N_to_int 2.
