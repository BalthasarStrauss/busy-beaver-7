(* BSIM7_2916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110772826 ops=26147774 p=12 *)
Lemma bsim_2916_00 : halts (TM_from_str "1RB1LG_1LC0RF_1RD1LB_---1RE_1RD0RB_1LG1RB_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147790). vm_cast_no_check (eq_refl (Some true)). Qed.
