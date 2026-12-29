(* BSIM7_2245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10730726681 ops=11815868 p=12 *)
Lemma bsim_2245_00 : halts (TM_from_str "1RB0RC_1LC1LE_1RA1RD_1LF1RE_1RD0LB_---1LG_0LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11815884). vm_cast_no_check (eq_refl (Some true)). Qed.
