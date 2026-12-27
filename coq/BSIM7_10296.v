(* BSIM7_10296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116296306895537 ops=43939544 p=12 *)
Lemma bsim_10296_00 : halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_0LC1LE_0RC0LB_1RA0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43939560). vm_cast_no_check (eq_refl (Some true)). Qed.
