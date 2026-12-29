(* BSIM7_451.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36128362956 ops=834795 p=12 *)
Lemma bsim_451_00 : halts (TM_from_str "1RB0RG_0LC1RE_---1LD_1RE1LF_1LF0RF_1RA0LB_0RG1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 834811). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36128362949 ops=834795 p=12 *)
Lemma bsim_451_01 : halts (TM_from_str "1RB0RG_0LC1RE_---1LD_1RE1LF_1LF0RF_1RA0LB_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 834811). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36128362949 ops=834795 p=12 *)
Lemma bsim_451_02 : halts (TM_from_str "1RB0RG_0LC1RE_---1LD_1RE1LF_1LF0RF_1RA0LB_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 834811). vm_cast_no_check (eq_refl (Some true)). Qed.
