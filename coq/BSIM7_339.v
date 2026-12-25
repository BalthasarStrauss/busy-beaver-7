(* BSIM7_339.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 339) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42084698496937 ops=22557869 p=12 *)
Lemma bsim_339_00 : halts (TM_from_str "1RB1RE_0RC---_1RD1LG_1LE1RD_0RF0RA_1LG1RD_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22557885). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31904689100683 ops=32911353 p=12 *)
Lemma bsim_339_01 : halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LB---_1RF0RA_0RA0RG_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32911369). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=171014263946718 ops=37750339 p=12 *)
Lemma bsim_339_02 : halts (TM_from_str "1RB0RB_1RC1LE_1RD0LC_0RE1RG_1LF1RA_1LC1LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37750355). vm_cast_no_check (eq_refl (Some true)). Qed.
