(* BSIM7_13302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553133045499 ops=21266475 p=12 *)
Lemma bsim_13302_00 : halts (TM_from_str "1RB---_1RC0RD_1LC0RB_1RE0RA_1LF1LB_1LG0LF_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21266491). vm_cast_no_check (eq_refl (Some true)). Qed.
