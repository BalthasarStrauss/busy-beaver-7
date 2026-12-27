(* BSIM7_10045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286630370137 ops=43740792 p=12 *)
Lemma bsim_10045_00 : halts (TM_from_str "1RB0RG_1RC0RB_1LD0RB_1LF1RE_1LA0RC_0LE0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
