(* BSIM7_9155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93686748667 ops=30859533 p=12 *)
Lemma bsim_9155_00 : halts (TM_from_str "1RB1LG_0LB0RC_0RD---_1RE0LF_1RF0RD_1LA0RA_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30859549). vm_cast_no_check (eq_refl (Some true)). Qed.
