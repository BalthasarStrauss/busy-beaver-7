(* BSIM7_101.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=8598461769 ops=420613 p=12 *)
Lemma bsim_101_00 : ~ halts (TM_from_str "1RB1LG_1RC0RG_1LD1LE_1RE0LC_1RF0RD_---1RA_1LE1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=8598461769 ops=420613 p=12 *)
Lemma bsim_101_01 : ~ halts (TM_from_str "1RB1RG_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LE1RA_0LA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=13373781425 ops=422689 p=12 *)
Lemma bsim_101_02 : halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1LB1LE_0LF0LB_1LC0LB_1LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 422705). vm_cast_no_check (eq_refl (Some true)). Qed.
