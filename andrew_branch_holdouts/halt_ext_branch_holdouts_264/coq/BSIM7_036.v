(* BSIM7_036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 36) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91888309708 ops=42184833 p=6 *)
Lemma bsim_036_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA1LG_1LF0RB_1RA---_0LA1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42184849). vm_cast_no_check (eq_refl (Some true)). Qed.
