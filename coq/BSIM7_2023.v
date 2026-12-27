(* BSIM7_2023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9764009812054 ops=29103215 p=12 *)
Lemma bsim_2023_00 : halts (TM_from_str "1RB1RE_0LC0RA_0RE1LD_1LC0LD_0RG0RF_1LA1RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29103231). vm_cast_no_check (eq_refl (Some true)). Qed.
