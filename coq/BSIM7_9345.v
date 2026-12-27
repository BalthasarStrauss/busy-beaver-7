(* BSIM7_9345.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217118486646670 ops=41940553 p=12 *)
Lemma bsim_9345_00 : halts (TM_from_str "1RB0RG_0RC0LF_1LD1RC_1LE0LB_1RB0LE_1RA0RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41940569). vm_cast_no_check (eq_refl (Some true)). Qed.
