(* BSIM7_7334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6090069519299708 ops=277260745 p=12 *)
Lemma bsim_7334_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1RA1RD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 277260761). vm_cast_no_check (eq_refl (Some true)). Qed.
