(* BSIM7_7468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776688171327 ops=22730721 p=10 *)
Lemma bsim_7468_00 : halts (TM_from_str "1RB1LE_1RC1RE_1LD---_1RG1RA_0LF0LF_1LD0LE_0RF0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730737). vm_cast_no_check (eq_refl (Some true)). Qed.
