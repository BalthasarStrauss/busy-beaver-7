(* BSIM7_4923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190878438620152 ops=68628344 p=12 *)
Lemma bsim_4923_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1RC_1LF1LG_0LB1LF_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68628360). vm_cast_no_check (eq_refl (Some true)). Qed.
