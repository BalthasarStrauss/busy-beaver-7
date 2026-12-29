(* BSIM7_734.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996257 ops=1507566 p=12 *)
Lemma bsim_734_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC0LG_1RA1LB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996280 ops=1507566 p=12 *)
Lemma bsim_734_01 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC0LG_1RA1LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996261 ops=1507566 p=12 *)
Lemma bsim_734_02 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC0LG_1RA1LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.
