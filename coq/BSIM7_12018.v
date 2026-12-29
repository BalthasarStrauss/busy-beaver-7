(* BSIM7_12018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224892 ops=31033379 p=12 *)
Lemma bsim_12018_00 : halts (TM_from_str "1RB0RB_1LC1RE_0RF1LD_0LE---_0RF1LG_0LG1RA_1LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
