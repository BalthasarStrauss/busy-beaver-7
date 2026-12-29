(* BSIM7_244.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3006994410 ops=503507 p=12 *)
Lemma bsim_244_00 : ~ halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RC_0LC1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 503523). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=3008079326 ops=503507 p=12 *)
Lemma bsim_244_01 : ~ halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1LC1RC_0LC1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 503523). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=3006994410 ops=503507 p=12 *)
Lemma bsim_244_02 : ~ halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA1LA_1RC1RC_0LC1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 503523). vm_cast_no_check (eq_refl (Some false)). Qed.
