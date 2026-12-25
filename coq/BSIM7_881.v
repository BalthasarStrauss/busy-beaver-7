(* BSIM7_881.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70621118803 ops=29269078 p=12 *)
Lemma bsim_881_00 : halts (TM_from_str "1RB0RF_1LC1LD_1RD1LC_---1RE_1RA1RF_1RB0LG_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29269094). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8050857820778 ops=29270377 p=12 *)
Lemma bsim_881_01 : halts (TM_from_str "1RB1LD_1RC0RA_1LD0RG_1RE0LD_0LA1RF_0RB---_0RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29270393). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20847429739979 ops=29333707 p=8 *)
Lemma bsim_881_02 : halts (TM_from_str "1RB0LD_0RC1LE_1RD1RF_1LB0RD_0LA0LG_1RC0LB_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29333723). vm_cast_no_check (eq_refl (Some true)). Qed.
