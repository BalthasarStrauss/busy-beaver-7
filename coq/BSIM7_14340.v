(* BSIM7_14340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115830816231093 ops=22523287 p=12 *)
Lemma bsim_14340_00 : halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_0RE1RC_1RF1RA_1LB0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22523303). vm_cast_no_check (eq_refl (Some true)). Qed.
