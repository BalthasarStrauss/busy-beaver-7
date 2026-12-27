(* BSIM7_3146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96502473188689 ops=37822744 p=12 *)
Lemma bsim_3146_00 : halts (TM_from_str "1RB1LE_1RC1RD_0RD1RC_1LA0RF_0LD1LB_0RG0RB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822760). vm_cast_no_check (eq_refl (Some true)). Qed.
