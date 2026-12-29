(* BSIM7_7351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1369720868084348 ops=282635188 p=12 *)
Lemma bsim_7351_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_1RE0RC_0RA0RF_0RB---_0RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 282635204). vm_cast_no_check (eq_refl (Some true)). Qed.
