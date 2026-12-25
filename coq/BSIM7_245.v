(* BSIM7_245.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22222380574 ops=33812210 p=11 *)
Lemma bsim_245_00 : halts (TM_from_str "1RB1LA_1LA1RC_1LE1RD_0LA0RB_0LG1LF_0LD1LE_---0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 33812226). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101572166019838 ops=42645279 p=12 *)
Lemma bsim_245_01 : halts (TM_from_str "1RB0LC_1LA0LE_1LD---_1LA1LG_0LG1RF_0RE0RF_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427249072249 ops=49533778 p=12 *)
Lemma bsim_245_02 : halts (TM_from_str "1RB1RF_0LC1LC_0RD1LC_1RA0LE_1LD0LE_0RG---_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49533794). vm_cast_no_check (eq_refl (Some true)). Qed.
