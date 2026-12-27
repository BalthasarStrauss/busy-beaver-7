(* BSIM7_5477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91153779503654 ops=34779181 p=10 *)
Lemma bsim_5477_00 : halts (TM_from_str "1RB0RD_1RC0RB_0LA1RA_1LC1LE_0LD0LF_---0LG_1LC0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34779197). vm_cast_no_check (eq_refl (Some true)). Qed.
