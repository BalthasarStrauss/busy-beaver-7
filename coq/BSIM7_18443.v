(* BSIM7_18443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36596231877 ops=23227665 p=12 *)
Lemma bsim_18443_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1RE1LF_0RB1LG_0LD1RB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227681). vm_cast_no_check (eq_refl (Some true)). Qed.
