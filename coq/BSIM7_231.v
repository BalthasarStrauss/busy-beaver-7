(* BSIM7_231.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55822353579 ops=28309668 p=12 *)
Lemma bsim_231_00 : halts (TM_from_str "1RB0RF_1LC0LG_0RD1LB_0RA1LE_0LF1RA_1RD1LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42753220060124 ops=41202546 p=12 *)
Lemma bsim_231_01 : halts (TM_from_str "1RB0RD_1RC0RA_1LD1LC_1RE0LC_0RG1RF_1LF1RA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41202562). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4965067925604 ops=43645496 p=12 *)
Lemma bsim_231_02 : halts (TM_from_str "1RB0RC_0LA0LF_1LD0LC_1RE0LF_0RF0RD_1LC0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43645512). vm_cast_no_check (eq_refl (Some true)). Qed.
