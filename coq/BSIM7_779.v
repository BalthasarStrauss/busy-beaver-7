(* BSIM7_779.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93519199731322 ops=41961330 p=12 *)
Lemma bsim_779_00 : halts (TM_from_str "1RB1RE_1RC0LF_0RD0RF_1RE1RA_1LB1RG_0LA0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41961346). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77616068788151 ops=42005274 p=12 *)
Lemma bsim_779_01 : halts (TM_from_str "1RB0RG_1RC1RE_0RD0LE_1RE1RD_1LF0LA_0LB0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42005290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=233296657251161 ops=42237420 p=12 *)
Lemma bsim_779_02 : halts (TM_from_str "1RB0RA_0LC1RG_1RE0RD_1LC---_0LB1LF_0LC0LF_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42237436). vm_cast_no_check (eq_refl (Some true)). Qed.
