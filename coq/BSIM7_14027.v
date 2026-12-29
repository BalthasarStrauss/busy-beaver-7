(* BSIM7_14027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184472755458 ops=20063463 p=12 *)
Lemma bsim_14027_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0LG_0RF1LE_1RA0LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20063479). vm_cast_no_check (eq_refl (Some true)). Qed.
