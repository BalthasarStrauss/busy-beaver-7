(* BSIM7_139.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15565470871 ops=472315 p=12 *)
Lemma bsim_139_00 : halts (TM_from_str "1RB0RG_1RC1LD_1LD0RA_1RE0LD_1RF1LB_0LB0LC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 472331). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11808219278 ops=473112 p=12 *)
Lemma bsim_139_01 : halts (TM_from_str "1RB0LF_1RC0RG_1RD---_1LE1LD_0RA0LD_1RF0RE_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 473128). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18676741647 ops=477398 p=12 *)
Lemma bsim_139_02 : halts (TM_from_str "1RB0RA_1LC1LG_1RA0LD_0LE1LF_0RF0RA_1LB---_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477414). vm_cast_no_check (eq_refl (Some true)). Qed.
