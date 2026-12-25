(* BSIM7_057.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 57) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=274627566965 ops=53733244 p=12 *)
Lemma bsim_057_00 : halts (TM_from_str "1RB1LE_0LC0RA_---1RD_1LE1RG_1LF1LD_1RC1RE_0RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53733260). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=233178132243 ops=54354612 p=12 *)
Lemma bsim_057_01 : halts (TM_from_str "1RB1RD_1LC0LA_---0LD_0RE1LB_0LF1RG_1LD1LE_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54354628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107919847693 ops=54496176 p=12 *)
Lemma bsim_057_02 : halts (TM_from_str "1RB1LD_1RC1RG_0LA0RB_1RF0RE_0LA1LE_0LG1RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54496192). vm_cast_no_check (eq_refl (Some true)). Qed.
