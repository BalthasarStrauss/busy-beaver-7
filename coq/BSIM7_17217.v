(* BSIM7_17217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50284828617692 ops=20383526 p=12 *)
Lemma bsim_17217_00 : halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_1LC1LB_0RC1RE_1RE0RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383542). vm_cast_no_check (eq_refl (Some true)). Qed.
