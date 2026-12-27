(* BSIM7_5838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33372228644613 ops=34527006 p=10 *)
Lemma bsim_5838_00 : halts (TM_from_str "1RB1RE_1RC1LB_0RD0LE_1LA1RG_---0LF_0LG0RC_1RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34527022). vm_cast_no_check (eq_refl (Some true)). Qed.
