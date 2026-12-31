(* BSIM7_18154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176983626 ops=21075677 p=12 *)
Lemma bsim_18154_00 : halts (TM_from_str "1RB1RB_0LC0LF_1LD1RC_0LE1LB_1RE0RC_1LG0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.
