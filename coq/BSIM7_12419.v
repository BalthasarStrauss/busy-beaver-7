(* BSIM7_12419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29733593013385 ops=40496489 p=8 *)
Lemma bsim_12419_00 : halts (TM_from_str "1RB0LE_1LC1RF_0RA1LD_0LE1LD_1RC1LD_1RG0RB_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
