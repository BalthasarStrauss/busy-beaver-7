(* BSIM7_4808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36003554383135 ops=27180508 p=7 *)
Lemma bsim_4808_00 : halts (TM_from_str "1RB0LA_1RC1RB_1LD1LE_---1LA_0RF1RE_0RB1RG_1LC0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27180524). vm_cast_no_check (eq_refl (Some true)). Qed.
