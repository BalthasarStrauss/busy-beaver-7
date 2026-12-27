(* BSIM7_11387.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11387) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31780377649467 ops=47192970 p=12 *)
Lemma bsim_11387_00 : halts (TM_from_str "1RB1RC_0RC0LC_1LD0RG_1LE0RD_0LF0LC_0RF1RA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47192986). vm_cast_no_check (eq_refl (Some true)). Qed.
