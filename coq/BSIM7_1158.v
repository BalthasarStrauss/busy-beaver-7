(* BSIM7_1158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100930543446 ops=20327137 p=12 *)
Lemma bsim_1158_00 : halts (TM_from_str "1RB0RG_1LC0RF_0LF1RD_1LC1LE_---1LB_0RA0LG_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
