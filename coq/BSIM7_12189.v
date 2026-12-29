(* BSIM7_12189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97773579831 ops=34851597 p=12 *)
Lemma bsim_12189_00 : halts (TM_from_str "1RB1RG_0LC1RE_1LD1LB_0RB1LC_0RF0RC_1RD1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34851613). vm_cast_no_check (eq_refl (Some true)). Qed.
