(* BSIM7_16801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32952828809993 ops=22283775 p=12 *)
Lemma bsim_16801_00 : halts (TM_from_str "1RB1RA_1RC0RA_1LD1RF_0LE0LD_0RF1LD_1LB0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22283791). vm_cast_no_check (eq_refl (Some true)). Qed.
