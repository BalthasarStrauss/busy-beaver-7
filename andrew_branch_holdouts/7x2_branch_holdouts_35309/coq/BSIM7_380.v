(* BSIM7_380.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38135828675 ops=699082 p=9 *)
Lemma bsim_380_00 : halts (TM_from_str "1RB1LF_0LC0LG_0RE1LD_1LE1RF_1RF0LA_1LB0RF_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 699098). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135828673 ops=699082 p=9 *)
Lemma bsim_380_01 : halts (TM_from_str "1RB1LF_0LC0LG_0RE1LD_1LE1RF_1RF0LA_1LB0RF_---0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 699098). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44491921421 ops=699082 p=9 *)
Lemma bsim_380_02 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RC0LA_1LB0RF_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 699098). vm_cast_no_check (eq_refl (Some true)). Qed.
