(* BSIM7_16924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59898009877463 ops=22792362 p=12 *)
Lemma bsim_16924_00 : halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1RE0RA_1RF0RD_1LG1RA_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792378). vm_cast_no_check (eq_refl (Some true)). Qed.
