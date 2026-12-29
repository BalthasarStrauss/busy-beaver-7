(* BSIM7_14842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54438799937305 ops=20639719 p=10 *)
Lemma bsim_14842_00 : halts (TM_from_str "1RB0LG_1LC1RF_1RB0LD_0RE1LE_1LB1LA_0RE0RB_---1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20639735). vm_cast_no_check (eq_refl (Some true)). Qed.
