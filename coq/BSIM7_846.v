(* BSIM7_846.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33425452259290 ops=45905501 p=12 *)
Lemma bsim_846_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LE1LD_1LA0LE_1LF0LA_---0LG_1LG1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45905517). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=171446319846634 ops=45953482 p=10 *)
Lemma bsim_846_01 : halts (TM_from_str "1RB0LA_1LC0RE_1RA0LD_1RA1LD_1RF0RB_0RC0RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45953498). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4965051899101 ops=45956564 p=8 *)
Lemma bsim_846_02 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1RA0LF_1RA1RC_0LG---_1RB0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 45956580). vm_cast_no_check (eq_refl (Some true)). Qed.
