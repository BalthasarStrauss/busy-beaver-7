(* BSIM7_254.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10185473974 ops=514070 p=12 *)
Lemma bsim_254_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB0RB_1LE0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 514086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10185261234 ops=514070 p=12 *)
Lemma bsim_254_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 514086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580224208 ops=514070 p=12 *)
Lemma bsim_254_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 514086). vm_cast_no_check (eq_refl (Some true)). Qed.
