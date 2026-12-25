(* BSIM7_467.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51077261612320 ops=32743847 p=12 *)
Lemma bsim_467_00 : halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1LA1LC_0RD1LF_---0RA_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=166553324104296 ops=40677905 p=12 *)
Lemma bsim_467_01 : halts (TM_from_str "1RB0LA_1RC1RF_1RD1RF_0RE0LG_0LF0RD_1LA---_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40677921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=125540863460 ops=48019562 p=12 *)
Lemma bsim_467_02 : ~ halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1RA0RA_0RE1RF_1RA1LG_0LE0LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 48019578). vm_cast_no_check (eq_refl (Some false)). Qed.
