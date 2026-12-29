(* BSIM7_5099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200095840463770 ops=72359042 p=12 *)
Lemma bsim_5099_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE0RG_1LG0LF_0LC---_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72359058). vm_cast_no_check (eq_refl (Some true)). Qed.
