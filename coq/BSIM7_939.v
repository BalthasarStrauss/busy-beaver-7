(* BSIM7_939.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21354219447418 ops=29384061 p=12 *)
Lemma bsim_939_00 : halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LG_1LB1RF_1RB0LA_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29384077). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87756412102791 ops=29872869 p=12 *)
Lemma bsim_939_01 : halts (TM_from_str "1RB---_1LC0RG_1LD0RD_1LA1RE_1LD1LF_1LB0LE_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29872885). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21343590904724 ops=29906449 p=12 *)
Lemma bsim_939_02 : halts (TM_from_str "1RB0LC_1LC1RF_1LA1LD_1LE1LC_1LB1RA_1RG0RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29906465). vm_cast_no_check (eq_refl (Some true)). Qed.
