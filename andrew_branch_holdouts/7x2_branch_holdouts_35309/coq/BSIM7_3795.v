(* BSIM7_3795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414564535 ops=32458013 p=12 *)
Lemma bsim_3795_00 : halts (TM_from_str "1RB1LA_1LC1RE_1LD1RC_0LC0LA_1RF0RC_1LG0RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458029). vm_cast_no_check (eq_refl (Some true)). Qed.
