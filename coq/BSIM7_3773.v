(* BSIM7_3773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66991981080432 ops=20238286 p=12 *)
Lemma bsim_3773_00 : halts (TM_from_str "1RB0RE_1RC1RG_1LD0RF_---1LA_1LB0LE_1RB0RC_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20238302). vm_cast_no_check (eq_refl (Some true)). Qed.
