(* BSIM7_18516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32339960476238 ops=23453880 p=12 *)
Lemma bsim_18516_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RD0LB_---1RE_1RF1RC_1LA1LF_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23453896). vm_cast_no_check (eq_refl (Some true)). Qed.
