(* BSIM7_13487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24733731673 ops=21347051 p=10 *)
Lemma bsim_13487_00 : halts (TM_from_str "1RB1LG_0LC1RA_0RF0LD_0LE1LD_1RF---_1LA1RF_1LC0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21347067). vm_cast_no_check (eq_refl (Some true)). Qed.
