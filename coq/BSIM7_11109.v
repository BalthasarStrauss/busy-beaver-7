(* BSIM7_11109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70034194655483 ops=33955283 p=12 *)
Lemma bsim_11109_00 : halts (TM_from_str "1RB0RG_1LC1LF_1RD0LB_1LB1RE_1RD1LA_0LD0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33955299). vm_cast_no_check (eq_refl (Some true)). Qed.
