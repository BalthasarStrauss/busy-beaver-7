(* BSIM7_4230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88043115038799 ops=29859160 p=12 *)
Lemma bsim_4230_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD---_1LA1LD_1RF1RG_1LB1RF_1LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29859176). vm_cast_no_check (eq_refl (Some true)). Qed.
