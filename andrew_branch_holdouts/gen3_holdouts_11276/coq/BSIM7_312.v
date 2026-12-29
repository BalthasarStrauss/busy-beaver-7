(* BSIM7_312.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=65457330652 ops=1228763 p=12 *)
Lemma bsim_312_00 : ~ halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228779). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=65457330652 ops=1228763 p=12 *)
Lemma bsim_312_01 : ~ halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_1RE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1228779). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=123184049538 ops=1509271 p=12 *)
Lemma bsim_312_02 : halts (TM_from_str "1RB0LD_0RC0RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1509287). vm_cast_no_check (eq_refl (Some true)). Qed.
