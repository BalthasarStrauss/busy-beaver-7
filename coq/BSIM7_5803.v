(* BSIM7_5803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26473922490997 ops=30126204 p=12 *)
Lemma bsim_5803_00 : halts (TM_from_str "1RB1RA_1LC0LG_1LE1LD_0LC0LB_1LF0RB_0RA---_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30126220). vm_cast_no_check (eq_refl (Some true)). Qed.
