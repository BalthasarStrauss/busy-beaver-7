(* BSIM7_1969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237494704538306 ops=28361471 p=12 *)
Lemma bsim_1969_00 : halts (TM_from_str "1RB0RC_1LC0LE_1RA1RD_0LG1LB_1RC1LF_0LG0LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28361487). vm_cast_no_check (eq_refl (Some true)). Qed.
