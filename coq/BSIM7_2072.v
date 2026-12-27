(* BSIM7_2072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28903239563371 ops=29657296 p=12 *)
Lemma bsim_2072_00 : halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_0LA1LE_1LE0LC_0LC1LG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29657312). vm_cast_no_check (eq_refl (Some true)). Qed.
