(* BSIM7_16355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37606168204794 ops=21525630 p=10 *)
Lemma bsim_16355_00 : halts (TM_from_str "1RB1LG_1RC0RB_0RD1RB_1RE---_1LF0LA_1LD1LE_1RF1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21525646). vm_cast_no_check (eq_refl (Some true)). Qed.
