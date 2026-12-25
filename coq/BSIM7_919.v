(* BSIM7_919.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668928007 ops=23029722 p=12 *)
Lemma bsim_919_00 : halts (TM_from_str "1RB1LF_1RC1RD_1LD0RB_1RE1LD_---1RF_0RG0LA_1LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41494952631 ops=23033273 p=12 *)
Lemma bsim_919_01 : halts (TM_from_str "1RB1LG_0RC1RB_0LD1RG_1LE0LF_0RF0LD_---0RG_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23033289). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140859664828 ops=23040723 p=10 *)
Lemma bsim_919_02 : halts (TM_from_str "1RB1LE_0RC0LA_1LD0RB_1LE1LG_1LF1LC_1LB0LF_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23040739). vm_cast_no_check (eq_refl (Some true)). Qed.
