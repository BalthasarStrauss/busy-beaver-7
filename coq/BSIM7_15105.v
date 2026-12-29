(* BSIM7_15105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184460172428 ops=20063463 p=12 *)
Lemma bsim_15105_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0LG_0RF1LE_1RA1RA_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20063479). vm_cast_no_check (eq_refl (Some true)). Qed.
