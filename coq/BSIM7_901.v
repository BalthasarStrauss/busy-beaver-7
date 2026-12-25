(* BSIM7_901.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8151746893701 ops=39545442 p=6 *)
Lemma bsim_901_00 : halts (TM_from_str "1RB1RG_0RC1RE_1RD0RA_0RE0LD_1LF1RC_1LD---_1LE1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39545458). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27500911210 ops=40217602 p=8 *)
Lemma bsim_901_01 : halts (TM_from_str "1RB1RD_1LC0RA_1RE1LD_1RB1LB_0LF0LE_1LD1LG_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40217618). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74465930175647 ops=40328036 p=12 *)
Lemma bsim_901_02 : halts (TM_from_str "1RB0RF_1RC0LB_0RD0RG_1LE1RA_1LB0RD_1RE1LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40328052). vm_cast_no_check (eq_refl (Some true)). Qed.
