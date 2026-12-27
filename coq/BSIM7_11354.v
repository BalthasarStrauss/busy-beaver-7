(* BSIM7_11354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464771037826 ops=46989733 p=12 *)
Lemma bsim_11354_00 : halts (TM_from_str "1RB---_1LC1LF_1RD0RC_1RE0RC_0LB1LG_1LE0LG_1LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46989749). vm_cast_no_check (eq_refl (Some true)). Qed.
