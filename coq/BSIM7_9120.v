(* BSIM7_9120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301698524255 ops=27083432 p=12 *)
Lemma bsim_9120_00 : halts (TM_from_str "1RB0LF_1LC0LE_0LA1RD_---0RE_1RF0RG_1LA1RC_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
