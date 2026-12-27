(* BSIM7_8067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224887 ops=31033379 p=12 *)
Lemma bsim_8067_00 : halts (TM_from_str "1RB0RC_1LC1RD_1RG1RD_0RF1LE_1LD1LF_0LE1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
