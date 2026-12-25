(* BSIM7_732.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 732) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21543164221953 ops=25285454 p=12 *)
Lemma bsim_732_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_0LC0RD_0RF1RG_1RB1RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25285470). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301648846560 ops=25463721 p=12 *)
Lemma bsim_732_01 : halts (TM_from_str "1RB0LF_0LB1LC_1RD1LG_1LE0RC_0LA0RA_1LD0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25463737). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22630217292 ops=25548651 p=12 *)
Lemma bsim_732_02 : halts (TM_from_str "1RB1LC_0RC0LC_1RD0LA_1LE1RC_0RD1LF_0LE0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25548667). vm_cast_no_check (eq_refl (Some true)). Qed.
