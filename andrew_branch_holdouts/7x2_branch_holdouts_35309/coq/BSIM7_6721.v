(* BSIM7_6721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=690563632698 ops=187677380 p=6 *)
Lemma bsim_6721_00 : halts (TM_from_str "1RB---_1LC0RG_1RE0RD_0RB1LE_1RF0LE_1LD1RC_1LF1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 187677396). vm_cast_no_check (eq_refl (Some true)). Qed.
