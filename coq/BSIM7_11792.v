(* BSIM7_11792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28843225203 ops=24013182 p=5 *)
Lemma bsim_11792_00 : halts (TM_from_str "1RB1LB_1LC0RE_1RF0LD_0RE0LG_0RA0RD_1LA0LF_0RF---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24013198). vm_cast_no_check (eq_refl (Some true)). Qed.
