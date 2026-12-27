(* BSIM7_10299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159816065104180 ops=43964252 p=12 *)
Lemma bsim_10299_00 : halts (TM_from_str "1RB1RC_0LC1RG_1LE0RD_1RC0RA_1LF1LC_1RA0LB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43964268). vm_cast_no_check (eq_refl (Some true)). Qed.
