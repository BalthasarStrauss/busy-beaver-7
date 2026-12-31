(* BSIM7_18753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39768233301345 ops=24757506 p=12 *)
Lemma bsim_18753_00 : halts (TM_from_str "1RB1LF_0RC1RC_1LD0RB_1RE0LG_0LA0RF_0LE1LB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24757522). vm_cast_no_check (eq_refl (Some true)). Qed.
