(* BSIM7_560.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136745681510 ops=41892865 p=12 *)
Lemma bsim_560_00 : halts (TM_from_str "1RB0RG_0LC1RA_0LF0RD_1LE1LG_1LB---_0RF1RB_0LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41892881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=95559014699 ops=42194542 p=12 *)
Lemma bsim_560_01 : halts (TM_from_str "1RB0LC_0LC0RD_1LA1LB_1RE0RC_1LF1RB_0LG1LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42194558). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=93969187479 ops=42385169 p=12 *)
Lemma bsim_560_02 : halts (TM_from_str "1RB1LF_1RC0RE_1LD0RG_1LA1LD_1RB1RF_1RE0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42385185). vm_cast_no_check (eq_refl (Some true)). Qed.
