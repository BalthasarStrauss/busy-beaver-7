(* BSIM7_15343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70121317637 ops=25633862 p=12 *)
Lemma bsim_15343_00 : halts (TM_from_str "1RB0RF_0RC1RG_1LD1LF_1RE0LG_---0LC_0RD1LF_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
