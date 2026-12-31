(* BSIM7_17180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30037809680562 ops=23949548 p=12 *)
Lemma bsim_17180_00 : halts (TM_from_str "1RB0LC_1LA0RG_1LD1RF_0LE1LB_0LF---_0RF1RC_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23949564). vm_cast_no_check (eq_refl (Some true)). Qed.
