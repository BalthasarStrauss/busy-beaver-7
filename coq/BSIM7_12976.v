(* BSIM7_12976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36307834674 ops=23291626 p=12 *)
Lemma bsim_12976_00 : halts (TM_from_str "1RB0LG_0RC1LE_1LD0RB_1RE1LF_0LA1RC_---1LG_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23291642). vm_cast_no_check (eq_refl (Some true)). Qed.
