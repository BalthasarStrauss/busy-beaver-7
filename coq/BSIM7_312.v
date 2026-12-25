(* BSIM7_312.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216052674952702 ops=26290872 p=10 *)
Lemma bsim_312_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0RC_1LE1RG_1LA0LE_1RD0LF_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26290888). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=91782987133159 ops=39899351 p=12 *)
Lemma bsim_312_01 : halts (TM_from_str "1RB1LG_1RC0RA_1RD---_1LE0LF_1RG0LD_1LD1RF_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39899367). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42753134640447 ops=41322465 p=12 *)
Lemma bsim_312_02 : halts (TM_from_str "1RB1RA_1LC0RA_0LF1LD_1RD1LE_1LG0LB_0LD---_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322481). vm_cast_no_check (eq_refl (Some true)). Qed.
