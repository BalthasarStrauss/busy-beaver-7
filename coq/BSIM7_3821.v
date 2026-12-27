(* BSIM7_3821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16771434922455 ops=25309493 p=8 *)
Lemma bsim_3821_00 : halts (TM_from_str "1RB1LF_0LC0RD_1LD1LC_1RE1LB_---1RF_0RG0RF_1LG1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25309509). vm_cast_no_check (eq_refl (Some true)). Qed.
