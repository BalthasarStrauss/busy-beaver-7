(* BSIM7_16106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16471207508386 ops=20247371 p=12 *)
Lemma bsim_16106_00 : halts (TM_from_str "1RB---_1RC0LD_0RD0RG_1LE1RC_0RF0LE_0LD1LB_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20247387). vm_cast_no_check (eq_refl (Some true)). Qed.
