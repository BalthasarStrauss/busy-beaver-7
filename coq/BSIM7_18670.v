(* BSIM7_18670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87961085436214 ops=22171158 p=10 *)
Lemma bsim_18670_00 : halts (TM_from_str "1RB0LD_1LC1LG_1RD0LC_0RE1RA_0LB1RF_0RG---_0LC0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22171174). vm_cast_no_check (eq_refl (Some true)). Qed.
