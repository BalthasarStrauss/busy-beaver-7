(* BSIM7_16791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32151307323 ops=21550919 p=8 *)
Lemma bsim_16791_00 : halts (TM_from_str "1RB0RC_0LC---_0RD1RD_1LE1RA_0RG0LF_0LD0LD_1LC1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21550935). vm_cast_no_check (eq_refl (Some true)). Qed.
