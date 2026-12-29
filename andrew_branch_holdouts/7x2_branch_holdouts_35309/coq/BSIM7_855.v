(* BSIM7_855.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153899793113 ops=1547596 p=12 *)
Lemma bsim_855_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_---0LE_1LA1RC_1RD0LG_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273585 ops=1547596 p=12 *)
Lemma bsim_855_01 : halts (TM_from_str "1RB1LF_1RC1LB_1LB0LD_1LA1LE_1RF1LC_---0RG_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153901875165 ops=1547596 p=12 *)
Lemma bsim_855_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0RE1LE_---0LF_1RG0RA_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
