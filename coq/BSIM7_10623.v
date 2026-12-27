(* BSIM7_10623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310892757885 ops=30718258 p=12 *)
Lemma bsim_10623_00 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0RE0RF_1RB1LF_1RF0RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718274). vm_cast_no_check (eq_refl (Some true)). Qed.
