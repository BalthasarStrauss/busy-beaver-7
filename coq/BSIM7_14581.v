(* BSIM7_14581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53104690568911 ops=21337569 p=12 *)
Lemma bsim_14581_00 : halts (TM_from_str "1RB0RA_0LC1RG_1RE0RD_1RC0LF_1LF1RA_1LD0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21337585). vm_cast_no_check (eq_refl (Some true)). Qed.
