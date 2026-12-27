(* BSIM7_2759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74540692924286 ops=32019894 p=12 *)
Lemma bsim_2759_00 : halts (TM_from_str "1RB1LG_1LC0LE_0LD1LB_1LA1LD_1LC1RF_0RE0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32019910). vm_cast_no_check (eq_refl (Some true)). Qed.
