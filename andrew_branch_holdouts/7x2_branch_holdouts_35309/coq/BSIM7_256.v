(* BSIM7_256.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13940876232 ops=520006 p=12 *)
Lemma bsim_256_00 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 520022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13940876234 ops=520006 p=12 *)
Lemma bsim_256_01 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 520022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13940876236 ops=520006 p=12 *)
Lemma bsim_256_02 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 520022). vm_cast_no_check (eq_refl (Some true)). Qed.
