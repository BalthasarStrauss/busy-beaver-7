(* BSIM7_2719.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14577780426 ops=21079992 p=12 *)
Lemma bsim_2719_00 : halts (TM_from_str "1RB---_1LC1LG_0RF0RD_1LE1RD_1LB0LF_1RC1LF_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21080008). vm_cast_no_check (eq_refl (Some true)). Qed.
