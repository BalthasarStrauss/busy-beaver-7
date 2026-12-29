(* BSIM7_306.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=6860331865 ops=588837 p=12 *)
Lemma bsim_306_00 : ~ halts (TM_from_str "1RB0RE_1RC1RA_1LD0RB_---1LB_1LB0LF_0LG0LC_0RF1LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 588853). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=6860331859 ops=592009 p=12 *)
Lemma bsim_306_01 : ~ halts (TM_from_str "1RB1RD_1LC0RA_---1LA_1RA0RE_1LA0LF_0LG0LB_0RF1LE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 592025). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=7622808063 ops=592009 p=12 *)
Lemma bsim_306_02 : ~ halts (TM_from_str "1RB1RF_1LC0RA_---0RD_0RG1LE_1LA0LG_1RA0RE_0LD0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 592025). vm_cast_no_check (eq_refl (Some false)). Qed.
