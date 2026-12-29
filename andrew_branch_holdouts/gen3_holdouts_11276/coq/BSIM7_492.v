(* BSIM7_492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13501193907 ops=12018938 p=12 *)
Lemma bsim_492_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA0LB_1RF1RD_0LG1RB_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 12018954). vm_cast_no_check (eq_refl (Some true)). Qed.
