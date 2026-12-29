(* BSIM7_5514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147979509387 ops=88744357 p=9 *)
Lemma bsim_5514_00 : halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1LB0LB_1LA0RF_1RE0RG_1LD1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88744373). vm_cast_no_check (eq_refl (Some true)). Qed.
