(* BSIM7_576.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88187498833 ops=49831598 p=12 *)
Lemma bsim_576_00 : halts (TM_from_str "1RB1RD_0LC1RD_1RD1LB_0RE0RC_1LF1LA_1LG1LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49831614). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90718433831 ops=49841838 p=12 *)
Lemma bsim_576_01 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1LA1LD_1RF1LA_1RG0RC_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49841854). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=220583246936 ops=49866829 p=12 *)
Lemma bsim_576_02 : halts (TM_from_str "1RB0LC_1RC1RA_1LA1LD_1RE1RF_---1LF_1LE0RG_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49866845). vm_cast_no_check (eq_refl (Some true)). Qed.
