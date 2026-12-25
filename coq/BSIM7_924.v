(* BSIM7_924.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48998040927139 ops=24358031 p=12 *)
Lemma bsim_924_00 : halts (TM_from_str "1RB0LA_1LC0RC_0RD1LA_1LB1RE_0RF1RC_0RC1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24358047). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68933998884999 ops=24434813 p=12 *)
Lemma bsim_924_01 : halts (TM_from_str "1RB1LD_0RC0RC_1RD1LA_1RE0LD_0RF1RG_1LF1RA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24434829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=133041137650820 ops=24533358 p=12 *)
Lemma bsim_924_02 : halts (TM_from_str "1RB1RE_0RC0RF_0RD1LF_1LD1RA_1RG1LB_0LE0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24533374). vm_cast_no_check (eq_refl (Some true)). Qed.
