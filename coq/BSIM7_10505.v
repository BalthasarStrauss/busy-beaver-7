(* BSIM7_10505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=267791258825435 ops=44748645 p=10 *)
Lemma bsim_10505_00 : halts (TM_from_str "1RB0LA_1RC1RE_1LC0LD_1LB1LA_0RB0RF_0RG---_1LD0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44748661). vm_cast_no_check (eq_refl (Some true)). Qed.
