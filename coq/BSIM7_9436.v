(* BSIM7_9436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107712272139702 ops=42428069 p=12 *)
Lemma bsim_9436_00 : halts (TM_from_str "1RB1RB_0LC1RF_1LD1RC_0LF0LE_0RC1RG_0RA0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42428085). vm_cast_no_check (eq_refl (Some true)). Qed.
