(* BSIM7_9098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75827117344199 ops=23689072 p=7 *)
Lemma bsim_9098_00 : halts (TM_from_str "1RB1LA_1LC0LB_0LF0RD_1RE0RD_1RF1RA_1RG1LE_1RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23689088). vm_cast_no_check (eq_refl (Some true)). Qed.
