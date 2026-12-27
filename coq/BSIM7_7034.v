(* BSIM7_7034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27768803388 ops=34014382 p=7 *)
Lemma bsim_7034_00 : halts (TM_from_str "1RB0LF_0RC1RD_0RD0RE_1RE1RB_1LF0LG_1RA0LF_---1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34014398). vm_cast_no_check (eq_refl (Some true)). Qed.
