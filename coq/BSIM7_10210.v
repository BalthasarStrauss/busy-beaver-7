(* BSIM7_10210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313567084810590 ops=43769931 p=12 *)
Lemma bsim_10210_00 : halts (TM_from_str "1RB0RB_1LC0RA_0LF1LD_0RE1LE_1RA0LB_1RF1LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43769947). vm_cast_no_check (eq_refl (Some true)). Qed.
