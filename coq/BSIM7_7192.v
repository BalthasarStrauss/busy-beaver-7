(* BSIM7_7192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13937376086033 ops=33765981 p=12 *)
Lemma bsim_7192_00 : halts (TM_from_str "1RB0RG_1LC1RA_0RE1RD_---0RC_1LB0LF_1LG0LF_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33765997). vm_cast_no_check (eq_refl (Some true)). Qed.
