(* BSIM7_13375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123771216662 ops=28958311 p=12 *)
Lemma bsim_13375_00 : halts (TM_from_str "1RB1RE_1LC1RG_---1LD_1LE0LB_1LF0RA_0LG0RC_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28958327). vm_cast_no_check (eq_refl (Some true)). Qed.
