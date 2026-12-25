(* BSIM7_794.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4933463328528 ops=21985485 p=12 *)
Lemma bsim_794_00 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1LC_0RE0RF_1LF0RG_1LF0RC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21985501). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26062512601688 ops=22019344 p=12 *)
Lemma bsim_794_01 : halts (TM_from_str "1RB1LD_1RC0RB_0RD0RB_0LE1LF_0RF1RG_0LG---_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019360). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61572701487901 ops=22086644 p=12 *)
Lemma bsim_794_02 : halts (TM_from_str "1RB1RG_1RC0RA_1LD1RE_0RC0LE_1RA1LF_1LC0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
