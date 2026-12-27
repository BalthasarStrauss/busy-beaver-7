(* BSIM7_7942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139014323507992 ops=34414389 p=12 *)
Lemma bsim_7942_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1LA_1LE0RG_1LG0RA_0RC---_1RG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34414405). vm_cast_no_check (eq_refl (Some true)). Qed.
