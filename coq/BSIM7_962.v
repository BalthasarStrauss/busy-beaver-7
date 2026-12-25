(* BSIM7_962.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622689609170 ops=23646353 p=12 *)
Lemma bsim_962_00 : halts (TM_from_str "1RB---_1LC0RE_1LE1RD_0LD0RC_1LF1LB_1LG0RD_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646369). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11435776906240 ops=24047302 p=12 *)
Lemma bsim_962_01 : halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_0LC1LB_1LF0LG_1LA1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24047318). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101553198511395 ops=24303868 p=12 *)
Lemma bsim_962_02 : halts (TM_from_str "1RB1LG_1LC1LD_1RA1LD_1LE1RD_1LF0RE_0LB1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24303884). vm_cast_no_check (eq_refl (Some true)). Qed.
