(* BSIM7_8203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23696296645 ops=38382965 p=8 *)
Lemma bsim_8203_00 : halts (TM_from_str "1RB0LG_0LC0RE_0LF1RD_1LE1LF_0RB1LA_1LD1RC_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38382981). vm_cast_no_check (eq_refl (Some true)). Qed.
