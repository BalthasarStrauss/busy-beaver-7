(* BSIM7_7585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32810086695829 ops=25099369 p=12 *)
Lemma bsim_7585_00 : halts (TM_from_str "1RB0RG_1RC0RB_1LD0RD_1RE0LD_0RF---_1LC1RA_1RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25099385). vm_cast_no_check (eq_refl (Some true)). Qed.
