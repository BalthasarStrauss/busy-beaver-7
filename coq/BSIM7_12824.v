(* BSIM7_12824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54182305994 ops=26165210 p=12 *)
Lemma bsim_12824_00 : halts (TM_from_str "1RB1RD_1LC0LA_0RD1LB_0RE1RA_1LF1RB_0LF0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26165226). vm_cast_no_check (eq_refl (Some true)). Qed.
