(* BSIM7_3256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586188498380 ops=28661172 p=12 *)
Lemma bsim_3256_00 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1RE0RA_1LD0LC_0LA0LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
