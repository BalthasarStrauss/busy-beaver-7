(* BSIM7_7371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1669527637563 ops=293253482 p=6 *)
Lemma bsim_7371_00 : halts (TM_from_str "1RB---_1RC0RF_1RD0RB_1LE1RC_0RF0LE_0LD1RG_0RC0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 293253498). vm_cast_no_check (eq_refl (Some true)). Qed.
