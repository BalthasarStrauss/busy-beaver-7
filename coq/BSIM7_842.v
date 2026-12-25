(* BSIM7_842.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208549665697951 ops=45054540 p=12 *)
Lemma bsim_842_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LF0RG_1LB---_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45054556). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156466589235594 ops=45062371 p=12 *)
Lemma bsim_842_01 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_0LE0LA_1LA0RC_1RD1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45062387). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46912470953015 ops=45087126 p=12 *)
Lemma bsim_842_02 : halts (TM_from_str "1RB0RG_0RC0RE_1RD1RE_0LE0RA_1LC1LF_0LE0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45087142). vm_cast_no_check (eq_refl (Some true)). Qed.
