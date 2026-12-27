(* BSIM7_5648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21846322677 ops=35495452 p=12 *)
Lemma bsim_5648_00 : halts (TM_from_str "1RB1LF_1LC---_0LD0RD_1RE1LC_1RA1RF_1RG0LA_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35495468). vm_cast_no_check (eq_refl (Some true)). Qed.
