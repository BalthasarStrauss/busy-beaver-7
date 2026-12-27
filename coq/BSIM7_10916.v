(* BSIM7_10916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28101866235565 ops=46031736 p=8 *)
Lemma bsim_10916_00 : halts (TM_from_str "1RB1LF_1RC1RB_1RD0RB_1RE0LF_0LA1LE_1LG1LD_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46031752). vm_cast_no_check (eq_refl (Some true)). Qed.
