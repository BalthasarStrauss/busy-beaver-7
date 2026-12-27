(* BSIM7_2846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039984674961 ops=35728406 p=12 *)
Lemma bsim_2846_00 : halts (TM_from_str "1RB---_1LC1LF_1LG0RD_1RE1RD_1LB0RD_1LB0LE_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728422). vm_cast_no_check (eq_refl (Some true)). Qed.
