(* BSIM7_6231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144410508477495 ops=37843886 p=12 *)
Lemma bsim_6231_00 : halts (TM_from_str "1RB0LA_0RC1RC_1RD1RB_0RE0LB_1LE1RF_1RA1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37843902). vm_cast_no_check (eq_refl (Some true)). Qed.
