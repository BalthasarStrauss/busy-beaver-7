(* BSIM7_593.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=230645125193 ops=56273052 p=12 *)
Lemma bsim_593_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_1RA1LE_---0LF_1LG1LF_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56273068). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727340260 ops=56381611 p=12 *)
Lemma bsim_593_01 : halts (TM_from_str "1RB0RF_0LC1LB_1LF1LD_1RE0RB_1LB1RD_1RA0RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381627). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727339654 ops=56381611 p=12 *)
Lemma bsim_593_02 : halts (TM_from_str "1RB0RF_0LC1LB_1LF1LD_1RE0RB_1LE1RD_1RA1RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56381627). vm_cast_no_check (eq_refl (Some true)). Qed.
