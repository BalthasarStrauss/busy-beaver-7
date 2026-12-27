(* BSIM7_3631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90131582814453 ops=39894140 p=10 *)
Lemma bsim_3631_00 : halts (TM_from_str "1RB---_1LC0RC_1RD1RC_0RE0LC_1LF1RA_0LG0LF_0RB1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39894156). vm_cast_no_check (eq_refl (Some true)). Qed.
