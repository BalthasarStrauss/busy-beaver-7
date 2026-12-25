(* BSIM7_929.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195640998720 ops=25851887 p=4 *)
Lemma bsim_929_00 : halts (TM_from_str "1RB0LE_1RC0RA_0LD0RD_0RB0RE_1LF0RG_1LA0LF_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25851903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=103212422852 ops=26045876 p=12 *)
Lemma bsim_929_01 : halts (TM_from_str "1RB---_1RC0RC_1LD0RA_0LF1RE_1RD1RE_0RA1LG_0LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26045892). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97027926896 ops=26061300 p=12 *)
Lemma bsim_929_02 : halts (TM_from_str "1RB1RG_0LC---_1RE1LD_1LC0LA_0RF1RE_1RD0RG_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26061316). vm_cast_no_check (eq_refl (Some true)). Qed.
