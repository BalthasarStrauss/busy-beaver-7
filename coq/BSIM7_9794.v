(* BSIM7_9794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195987620067654 ops=42923832 p=12 *)
Lemma bsim_9794_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_1LB0LD_1RA0LG_0RE0RB_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42923848). vm_cast_no_check (eq_refl (Some true)). Qed.
