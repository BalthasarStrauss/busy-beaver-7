(* BSIM7_7909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47717678485545 ops=33760611 p=12 *)
Lemma bsim_7909_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0RE_1RE0RB_0RF0LF_1LG1RD_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33760627). vm_cast_no_check (eq_refl (Some true)). Qed.
