(* BSIM7_7005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139538720694 ops=30372295 p=10 *)
Lemma bsim_7005_00 : halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_0LE0LD_0RF0LC_1RC0RA_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30372311). vm_cast_no_check (eq_refl (Some true)). Qed.
