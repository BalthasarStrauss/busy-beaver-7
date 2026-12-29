(* BSIM7_12132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7858294140984 ops=27031247 p=12 *)
Lemma bsim_12132_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_0LB1LG_1LF0LD_1LA---_0LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27031263). vm_cast_no_check (eq_refl (Some true)). Qed.
