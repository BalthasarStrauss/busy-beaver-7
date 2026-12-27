(* BSIM7_3546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38310892757885 ops=30718258 p=12 *)
Lemma bsim_3546_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1RB0LG_0RA0RF_1RF0RA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718274). vm_cast_no_check (eq_refl (Some true)). Qed.
