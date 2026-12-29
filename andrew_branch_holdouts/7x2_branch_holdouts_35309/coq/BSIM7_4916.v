(* BSIM7_4916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=659396718142172 ops=68567784 p=12 *)
Lemma bsim_4916_00 : halts (TM_from_str "1RB0RA_1LC1LF_1LD0LB_1LE0RG_1RA0RC_1LG0LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68567800). vm_cast_no_check (eq_refl (Some true)). Qed.
