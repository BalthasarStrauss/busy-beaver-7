(* BSIM7_1956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138243463803479 ops=28242806 p=12 *)
Lemma bsim_1956_00 : halts (TM_from_str "1RB0LF_1LC1RC_0LD0RD_0RG1RE_1RF1RB_1LA1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28242822). vm_cast_no_check (eq_refl (Some true)). Qed.
