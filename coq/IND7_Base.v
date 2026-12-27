(* IND7_Base.v — Axiom-free BusyCoq Inductive72 base for BB(7) non-halting proofs *)
Require Export String NArith.
From BusyCoq Require Export Individual72.
From BusyCoq Require Import Inductive.

Module Inductive72 := Inductive BB72.
Export Inductive72.

Ltac solve_ind7_vm T :=
  apply (decide_hlin_nonhalt_spec default_config T);
  [ apply Config_WF_simple; reflexivity
  | vm_cast_no_check (eq_refl true) ].
