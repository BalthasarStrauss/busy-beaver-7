(* BSIM7_15826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90502723054 ops=27522271 p=12 *)
Lemma bsim_15826_00 : halts (TM_from_str "1RB1LD_1RC1RF_1RD0RB_1RE0LA_1LF1LG_0RG1LF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27522287). vm_cast_no_check (eq_refl (Some true)). Qed.
