(* BSIM7_9514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57022112745468 ops=42611546 p=6 *)
Lemma bsim_9514_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LE1LB_0LC1LG_0LD0RB_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42611562). vm_cast_no_check (eq_refl (Some true)). Qed.
