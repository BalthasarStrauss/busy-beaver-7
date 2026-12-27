(* BSIM7_3036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115586327118936 ops=34270135 p=12 *)
Lemma bsim_3036_00 : halts (TM_from_str "1RB---_1LC1LE_1RF1RD_1RG0LE_1LB0LB_0RD1RC_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34270151). vm_cast_no_check (eq_refl (Some true)). Qed.
