(* BSIM7_15561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20731870662756 ops=22892834 p=12 *)
Lemma bsim_15561_00 : halts (TM_from_str "1RB1RA_0LC0RA_1LD1LC_1LA0LE_1RB1LF_1LG1LB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22892850). vm_cast_no_check (eq_refl (Some true)). Qed.
