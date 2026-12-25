(* BSIM7_547.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62439286190 ops=31417829 p=12 *)
Lemma bsim_547_00 : halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0LA_1RF1RC_0LB1RE_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62450891111 ops=31429988 p=12 *)
Lemma bsim_547_01 : halts (TM_from_str "1RB0LF_0LC1RG_1LE0RD_1RC1RA_---0LF_1LG0LD_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31430004). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62435419503 ops=31429988 p=12 *)
Lemma bsim_547_02 : halts (TM_from_str "1RB1RE_0LC1RA_1LE0RD_1RC1RG_---0LF_1LA0LD_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31430004). vm_cast_no_check (eq_refl (Some true)). Qed.
