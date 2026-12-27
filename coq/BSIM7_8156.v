(* BSIM7_8156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54812481304501 ops=37170767 p=12 *)
Lemma bsim_8156_00 : halts (TM_from_str "1RB---_0RC1LG_1RD0RA_1LE0LG_0LB0LF_1LE0LF_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37170783). vm_cast_no_check (eq_refl (Some true)). Qed.
