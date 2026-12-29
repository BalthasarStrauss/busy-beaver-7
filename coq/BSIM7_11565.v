(* BSIM7_11565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63724575492729 ops=30796334 p=12 *)
Lemma bsim_11565_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD0RG_1LE---_0LA0RA_0RC0LD_0LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30796350). vm_cast_no_check (eq_refl (Some true)). Qed.
