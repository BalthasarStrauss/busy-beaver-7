(* BSIM7_16045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19683381858985 ops=20833914 p=10 *)
Lemma bsim_16045_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LG1LA_0LF1LA_1RA---_1RB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20833930). vm_cast_no_check (eq_refl (Some true)). Qed.
