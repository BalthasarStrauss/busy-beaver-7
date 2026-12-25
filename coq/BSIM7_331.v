(* BSIM7_331.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55878238664 ops=25429710 p=12 *)
Lemma bsim_331_00 : halts (TM_from_str "1RB0LD_1RC0RA_0LD---_1RE1LD_1LA1RF_0RD0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25429726). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49701414214433 ops=34909073 p=12 *)
Lemma bsim_331_01 : halts (TM_from_str "1RB0LB_0LC0LD_1RG1LD_0LE0LG_1RF0RE_1LA0RE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34909089). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128265337421119 ops=36533368 p=12 *)
Lemma bsim_331_02 : halts (TM_from_str "1RB0RD_1LC0RF_1LD0LB_1RE0LG_---0LF_0LA1RG_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36533384). vm_cast_no_check (eq_refl (Some true)). Qed.
