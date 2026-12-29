(* BSIM7_14158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54913192245394 ops=24082735 p=12 *)
Lemma bsim_14158_00 : halts (TM_from_str "1RB1RA_1RC0RG_1LD1RB_0LF0LE_---1LF_0LA1LC_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24082751). vm_cast_no_check (eq_refl (Some true)). Qed.
