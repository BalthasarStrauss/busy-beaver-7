(* BSIM7_12279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122534083557 ops=24434757 p=6 *)
Lemma bsim_12279_00 : halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_1LE1RC_1LB0LE_0RB0LC_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24434773). vm_cast_no_check (eq_refl (Some true)). Qed.
