(* BSIM7_11986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43951381460112 ops=26407703 p=12 *)
Lemma bsim_11986_00 : halts (TM_from_str "1RB0RA_0LC0RA_1RB1LD_1LE0LB_0LF1LG_1LC0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26407719). vm_cast_no_check (eq_refl (Some true)). Qed.
