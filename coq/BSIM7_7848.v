(* BSIM7_7848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37401723667 ops=32437162 p=12 *)
Lemma bsim_7848_00 : halts (TM_from_str "1RB0LE_1LC1RG_1LD1RC_0LD1LA_1RF1LE_1RE0RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437178). vm_cast_no_check (eq_refl (Some true)). Qed.
