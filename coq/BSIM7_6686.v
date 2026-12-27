(* BSIM7_6686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76804167351 ops=23620306 p=12 *)
Lemma bsim_6686_00 : halts (TM_from_str "1RB1LE_1LC1RC_0RG1LD_1LE0LF_1LA0LB_---1RA_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620322). vm_cast_no_check (eq_refl (Some true)). Qed.
