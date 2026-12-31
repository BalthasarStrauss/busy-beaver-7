(* BSIM7_17720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23226862009 ops=22321770 p=10 *)
Lemma bsim_17720_00 : halts (TM_from_str "1RB1RC_0RC---_1LD0RF_0RE0LE_1LG0RF_0LD1RA_1LC0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22321786). vm_cast_no_check (eq_refl (Some true)). Qed.
