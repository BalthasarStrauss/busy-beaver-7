(* BSIM7_11551.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40666174941850 ops=29329898 p=12 *)
Lemma bsim_11551_00 : halts (TM_from_str "1RB1RF_1LC1LD_0RA1RB_---0LE_1RC1LG_1RA0RF_0LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29329914). vm_cast_no_check (eq_refl (Some true)). Qed.
