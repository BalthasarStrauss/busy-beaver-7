(* BSIM7_5767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75763360734467 ops=25661596 p=12 *)
Lemma bsim_5767_00 : halts (TM_from_str "1RB---_0RC1LG_1RD0LG_1RE0RG_1LE0RF_1RA1LG_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25661612). vm_cast_no_check (eq_refl (Some true)). Qed.
