(* BSIM7_9215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51852371363538 ops=40958523 p=8 *)
Lemma bsim_9215_00 : halts (TM_from_str "1RB0RF_1LC0LD_0LE0RD_1LG1LB_1RF1LD_1RA1RF_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40958539). vm_cast_no_check (eq_refl (Some true)). Qed.
