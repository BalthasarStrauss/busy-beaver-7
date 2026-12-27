(* BSIM7_2150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147504655382415 ops=30437676 p=7 *)
Lemma bsim_2150_00 : halts (TM_from_str "1RB0LF_0LC0RA_1LG0RD_1RE---_1LA0RC_0LE0LF_1RG1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30437692). vm_cast_no_check (eq_refl (Some true)). Qed.
