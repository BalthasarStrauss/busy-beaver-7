(* BSIM7_15287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760878913005 ops=20306528 p=12 *)
Lemma bsim_15287_00 : halts (TM_from_str "1RB1LF_0RC1RD_0LD1RC_1LE0RG_1RF0LE_1RA0RE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
