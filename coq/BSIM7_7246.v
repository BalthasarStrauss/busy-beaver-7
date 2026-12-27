(* BSIM7_7246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26388408878138 ops=24149569 p=12 *)
Lemma bsim_7246_00 : halts (TM_from_str "1RB0RD_1LB0RC_---1RD_0RE0LE_1LF1RG_1LA0LF_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24149585). vm_cast_no_check (eq_refl (Some true)). Qed.
