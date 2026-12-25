(* BSIM7_875.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3851753872662 ops=26253685 p=12 *)
Lemma bsim_875_00 : halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LB0RE_0LD1RC_0RG1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26253701). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42741362777000 ops=26271601 p=12 *)
Lemma bsim_875_01 : halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_1LA1RF_0RF0RE_0LA0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26271617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=278493896288571 ops=26391194 p=10 *)
Lemma bsim_875_02 : halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_0RE1LE_0LF0LG_0RA---_0LD0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26391210). vm_cast_no_check (eq_refl (Some true)). Qed.
