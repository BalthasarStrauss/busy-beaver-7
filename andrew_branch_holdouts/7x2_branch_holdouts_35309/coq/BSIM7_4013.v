(* BSIM7_4013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40040548938 ops=38983639 p=11 *)
Lemma bsim_4013_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LF0LD_1RE1LD_1RA0RB_0LG1LB_---1RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 38983655). vm_cast_no_check (eq_refl (Some true)). Qed.
