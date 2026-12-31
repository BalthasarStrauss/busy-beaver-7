(* BSIM7_16007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13332886992842 ops=25023093 p=8 *)
Lemma bsim_16007_00 : halts (TM_from_str "1RB0RG_1RC0RF_0RD0LF_1RE1RF_1RF0RA_1LC0LA_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25023109). vm_cast_no_check (eq_refl (Some true)). Qed.
