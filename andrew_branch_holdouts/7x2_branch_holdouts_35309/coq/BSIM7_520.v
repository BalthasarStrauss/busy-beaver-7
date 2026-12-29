(* BSIM7_520.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98564868268 ops=1006187 p=12 *)
Lemma bsim_520_00 : halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0LE1LD_0RB1LF_1LG0LD_0RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1006203). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98564868268 ops=1006187 p=12 *)
Lemma bsim_520_01 : halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0LE1LD_0RB1LF_1LG0LD_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1006203). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42091012082 ops=1010762 p=12 *)
Lemma bsim_520_02 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB---_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1010778). vm_cast_no_check (eq_refl (Some true)). Qed.
