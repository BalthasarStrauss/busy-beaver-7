(* BSIM7_14805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129084963250475 ops=25911128 p=12 *)
Lemma bsim_14805_00 : halts (TM_from_str "1RB1LE_1LC1RC_1LD0RB_---1LA_0LA0RF_1LG0LF_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25911144). vm_cast_no_check (eq_refl (Some true)). Qed.
