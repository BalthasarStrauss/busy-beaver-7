(* BSIM7_17973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53910576657371 ops=20570644 p=10 *)
Lemma bsim_17973_00 : halts (TM_from_str "1RB---_0RC1RA_1RD0LG_1RE1RB_1LF0RB_1LC0LF_1LF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20570660). vm_cast_no_check (eq_refl (Some true)). Qed.
