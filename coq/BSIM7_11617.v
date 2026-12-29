(* BSIM7_11617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821432438631 ops=40496489 p=8 *)
Lemma bsim_11617_00 : halts (TM_from_str "1RB0LD_1LC1RF_0RA1LD_1RE1LD_0RA1LA_0RG0RB_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
