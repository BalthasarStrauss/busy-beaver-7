(* BSIM7_3995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3730939908 ops=37638819 p=12 *)
Lemma bsim_3995_00 : ~ halts (TM_from_str "1RB1LG_1LC0LB_1RF1RD_1RG0LE_1RC0RF_1LB1RE_0RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 37638835). vm_cast_no_check (eq_refl (Some false)). Qed.
