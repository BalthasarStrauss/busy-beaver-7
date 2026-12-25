(* BSIM7_599.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211236770065 ops=57359915 p=12 *)
Lemma bsim_599_00 : halts (TM_from_str "1RB0LF_1LC1LB_1LD0LD_0RE1LC_1RA0RF_1RG1RE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57359931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76113205139 ops=57696854 p=12 *)
Lemma bsim_599_01 : halts (TM_from_str "1RB0LE_1LC1RF_1RD1RC_1LA1LG_1RF1LE_1LD0RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57696870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76166854538 ops=57698021 p=12 *)
Lemma bsim_599_02 : halts (TM_from_str "1RB0RB_0RC1LD_1LA1RC_0LE1LC_1LF1LE_1RG0LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57698037). vm_cast_no_check (eq_refl (Some true)). Qed.
