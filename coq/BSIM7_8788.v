(* BSIM7_8788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1331459576185 ops=40507051 p=9 *)
Lemma bsim_8788_00 : halts (TM_from_str "1RB0LF_1RC1RF_1LD0LC_1LE1LC_1RA0RG_0RE0RA_---1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 40507067). vm_cast_no_check (eq_refl (Some true)). Qed.
