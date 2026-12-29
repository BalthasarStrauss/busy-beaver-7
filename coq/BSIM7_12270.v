(* BSIM7_12270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20973662932490 ops=23058707 p=8 *)
Lemma bsim_12270_00 : halts (TM_from_str "1RB---_1RC1RG_1RD0RG_1LE1RB_1RA0LF_0LE1LF_0LA1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058723). vm_cast_no_check (eq_refl (Some true)). Qed.
