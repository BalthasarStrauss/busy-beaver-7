(* BSIM7_004.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1404363353 ops=205647 p=12 *)
Lemma bsim_004_00 : ~ halts (TM_from_str "1RB0RE_0LC0LA_0LD1LC_1RA1LF_1RA1RG_0LB1RD_0RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 205663). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=901831074 ops=209392 p=12 *)
Lemma bsim_004_01 : ~ halts (TM_from_str "1RB0LF_1RC0RC_1LB1RD_0RE0RB_1LF1RG_1LA1LF_0LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 209408). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=901831077 ops=209404 p=12 *)
Lemma bsim_004_02 : ~ halts (TM_from_str "1RB1LG_1RC1RB_1LD0RB_1LE0LE_1RD1LF_0LA0LD_0RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 209420). vm_cast_no_check (eq_refl (Some false)). Qed.
