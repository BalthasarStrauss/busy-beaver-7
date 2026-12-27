(* BSIM7_7665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72273187049 ops=27247298 p=12 *)
Lemma bsim_7665_00 : halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_0RA0RD_1LF0RA_1LC0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247314). vm_cast_no_check (eq_refl (Some true)). Qed.
