(* BSIM7_876.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547750259524 ops=26803983 p=12 *)
Lemma bsim_876_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0RA_1RA1LF_0LB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33320119321754 ops=27139717 p=12 *)
Lemma bsim_876_01 : halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_1RA1LF_0RD1LG_0RG1RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54214612156 ops=27228239 p=12 *)
Lemma bsim_876_02 : halts (TM_from_str "1RB0RB_1LC1LE_1RD0LB_0RD0RA_1RD1LF_0LE1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27228255). vm_cast_no_check (eq_refl (Some true)). Qed.
