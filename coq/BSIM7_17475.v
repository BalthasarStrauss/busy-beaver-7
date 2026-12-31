(* BSIM7_17475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9875254827467 ops=22443328 p=7 *)
Lemma bsim_17475_00 : halts (TM_from_str "1RB1LE_1RC0RC_0LD1RE_1RE1LD_0LG1LF_1LC0LA_---1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22443344). vm_cast_no_check (eq_refl (Some true)). Qed.
