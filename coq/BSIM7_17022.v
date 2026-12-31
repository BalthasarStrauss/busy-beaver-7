(* BSIM7_17022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91789115834694 ops=23538022 p=12 *)
Lemma bsim_17022_00 : halts (TM_from_str "1RB0RA_1RC0LB_0RD1LB_1RE1RC_1LC0RF_---1RG_0RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23538038). vm_cast_no_check (eq_refl (Some true)). Qed.
