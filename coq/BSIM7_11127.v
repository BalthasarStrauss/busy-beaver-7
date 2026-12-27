(* BSIM7_11127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40775886069010 ops=36865685 p=12 *)
Lemma bsim_11127_00 : halts (TM_from_str "1RB1LB_0LC0RE_1RD1LC_1RG1RE_1RF0RA_1LC0RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865701). vm_cast_no_check (eq_refl (Some true)). Qed.
