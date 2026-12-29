(* BSIM7_757.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123126945405 ops=1507573 p=12 *)
Lemma bsim_757_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA1RA_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126945409 ops=1507573 p=12 *)
Lemma bsim_757_01 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA1RC_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126945409 ops=1507573 p=12 *)
Lemma bsim_757_02 : halts (TM_from_str "1RB0LF_1LC1RG_0RD0LC_0LB1RE_0LA1RD_1RD---_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.
