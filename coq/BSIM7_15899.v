(* BSIM7_15899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21336997969211 ops=26969111 p=12 *)
Lemma bsim_15899_00 : halts (TM_from_str "1RB0RG_1RC0RF_1LD1RF_0RF1LE_0LC0LE_1RA0RA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26969127). vm_cast_no_check (eq_refl (Some true)). Qed.
