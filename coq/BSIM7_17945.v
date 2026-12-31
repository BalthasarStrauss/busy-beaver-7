(* BSIM7_17945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126079306831 ops=21852385 p=12 *)
Lemma bsim_17945_00 : halts (TM_from_str "1RB1LF_0LC---_1LC0RD_1RE0LF_0RC1RD_1LG1LA_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21852401). vm_cast_no_check (eq_refl (Some true)). Qed.
