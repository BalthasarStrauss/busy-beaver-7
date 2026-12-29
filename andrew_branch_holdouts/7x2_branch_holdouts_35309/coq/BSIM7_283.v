(* BSIM7_283.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40002620481 ops=552413 p=12 *)
Lemma bsim_283_00 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 552429). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40002620481 ops=552413 p=12 *)
Lemma bsim_283_01 : halts (TM_from_str "1RB1RD_1RC0LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 552429). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40002620481 ops=552413 p=12 *)
Lemma bsim_283_02 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 552429). vm_cast_no_check (eq_refl (Some true)). Qed.
