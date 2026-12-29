(* BSIM7_12926.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112748330556 ops=41300411 p=12 *)
Lemma bsim_12926_00 : halts (TM_from_str "1RB0RC_1LC1RA_0LD1LC_1LE1LA_0RF1RB_---1RG_0RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41300427). vm_cast_no_check (eq_refl (Some true)). Qed.
