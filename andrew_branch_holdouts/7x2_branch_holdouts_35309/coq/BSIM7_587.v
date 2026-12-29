(* BSIM7_587.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59470886420 ops=1302778 p=7 *)
Lemma bsim_587_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1LE_1RE1RF_1LC0LE_0RB1RF_0LA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 1302794). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59470886420 ops=1302778 p=7 *)
Lemma bsim_587_01 : halts (TM_from_str "1RB---_1RC1RG_0RD1LE_1RE1RF_1LC0LE_0RB1RF_1LA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 1302794). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59974141706 ops=1342421 p=12 *)
Lemma bsim_587_02 : halts (TM_from_str "1RB0RF_0LC0RG_1LB1LD_1RE1LC_---1RA_0RA1RF_0LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1342437). vm_cast_no_check (eq_refl (Some true)). Qed.
