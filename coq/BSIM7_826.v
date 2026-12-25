(* BSIM7_826.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196483954200746 ops=38132187 p=12 *)
Lemma bsim_826_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_1RA1LB_1RG0RD_---1RA_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38132203). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21549710373288 ops=38280211 p=12 *)
Lemma bsim_826_01 : halts (TM_from_str "1RB1LD_0LC1RF_1RE0LD_1RA1LC_---1RA_0LF1RG_1LD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38280227). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140737656163724 ops=38973104 p=12 *)
Lemma bsim_826_02 : halts (TM_from_str "1RB0LD_0RC0RG_1LD1LD_1LE1LA_---0LF_1LA0LA_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38973120). vm_cast_no_check (eq_refl (Some true)). Qed.
