(* BSIM7_166.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610633023 ops=24826835 p=12 *)
Lemma bsim_166_00 : halts (TM_from_str "1RB1LG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB---_0RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=95762366060539 ops=42631572 p=12 *)
Lemma bsim_166_01 : halts (TM_from_str "1RB1LE_1LC0LB_1RD1LB_---1RE_1RF0RB_0RG0LD_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42631588). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512625634256 ops=48743248 p=12 *)
Lemma bsim_166_02 : halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LD0LE_0LF0RF_0LB0RG_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
