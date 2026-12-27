(* BSIM7_10579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973672903962 ops=25551542 p=8 *)
Lemma bsim_10579_00 : halts (TM_from_str "1RB1LG_1LC0RF_1LA0LD_1RE1LC_1LD---_0RB1RF_1LC1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25551558). vm_cast_no_check (eq_refl (Some true)). Qed.
