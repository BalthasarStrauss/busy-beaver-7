(* BSIM7_287.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19314385501452 ops=24846775 p=9 *)
Lemma bsim_287_00 : halts (TM_from_str "1RB---_1LC1LF_1LD1LB_1LE0RG_1RC0LA_1RD0LD_0RD0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24846791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28093469198885 ops=26748191 p=12 *)
Lemma bsim_287_01 : halts (TM_from_str "1RB0RG_0RC0LC_1LD1RA_0LE0LD_1LB1LF_0LA0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26748207). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=66973449896 ops=31840878 p=12 *)
Lemma bsim_287_02 : ~ halts (TM_from_str "1RB1LD_1LC1LD_1RE0LD_0LB1RG_1RF1RC_---1RD_0RG0RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 31840894). vm_cast_no_check (eq_refl (Some false)). Qed.
