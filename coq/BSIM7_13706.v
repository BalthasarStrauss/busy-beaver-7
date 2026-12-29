(* BSIM7_13706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39937255563 ops=21211789 p=12 *)
Lemma bsim_13706_00 : halts (TM_from_str "1RB1RE_0LC0LF_1RA1LD_0LE0LA_0RA1LF_1LG1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
