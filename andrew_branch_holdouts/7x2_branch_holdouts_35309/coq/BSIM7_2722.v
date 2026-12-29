(* BSIM7_2722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14577774024 ops=21079992 p=12 *)
Lemma bsim_2722_00 : halts (TM_from_str "1RB---_1LC1LG_1RC0RD_1LE1RD_1LB0LF_1RC1LF_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21080008). vm_cast_no_check (eq_refl (Some true)). Qed.
