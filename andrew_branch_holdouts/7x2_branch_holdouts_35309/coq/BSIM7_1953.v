(* BSIM7_1953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2387483372320 ops=7903383 p=12 *)
Lemma bsim_1953_00 : halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RD_1LF0LC_1LG0LB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7903399). vm_cast_no_check (eq_refl (Some true)). Qed.
