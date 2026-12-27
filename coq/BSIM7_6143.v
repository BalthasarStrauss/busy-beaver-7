(* BSIM7_6143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20515274723 ops=28002563 p=12 *)
Lemma bsim_6143_00 : halts (TM_from_str "1RB1LG_1LC0LB_1RD1LB_0RG0RE_0LC0RF_---1RG_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28002579). vm_cast_no_check (eq_refl (Some true)). Qed.
