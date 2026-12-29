(* BSIM7_15010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240722630 ops=26166416 p=12 *)
Lemma bsim_15010_00 : halts (TM_from_str "1RB0LF_0RC1LG_1LD1RA_1RE---_1RC1LE_0RG1LA_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
