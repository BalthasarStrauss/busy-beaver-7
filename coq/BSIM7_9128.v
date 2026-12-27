(* BSIM7_9128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35161602790639 ops=28265504 p=8 *)
Lemma bsim_9128_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD1LE_0RA0LC_1RF0LG_---0RB_1LC0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28265520). vm_cast_no_check (eq_refl (Some true)). Qed.
