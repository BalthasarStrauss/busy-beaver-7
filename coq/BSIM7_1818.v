(* BSIM7_1818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38714582457254 ops=26536571 p=10 *)
Lemma bsim_1818_00 : halts (TM_from_str "1RB---_1LC1RG_1RA1RD_0LF0RE_0RD1RB_1LG1LF_1RC0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26536587). vm_cast_no_check (eq_refl (Some true)). Qed.
