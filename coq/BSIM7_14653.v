(* BSIM7_14653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70121310674 ops=25633862 p=12 *)
Lemma bsim_14653_00 : halts (TM_from_str "1RB0RF_1RC1RE_0LD1LA_0RB1LD_1RA1LF_0RG0LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
