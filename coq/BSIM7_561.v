(* BSIM7_561.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106402088129 ops=42417208 p=12 *)
Lemma bsim_561_00 : halts (TM_from_str "1RB1RE_0RC1LF_1LC0RD_1RG1RA_1LB1LD_---0LG_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42417224). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=309879350067421 ops=42618483 p=12 *)
Lemma bsim_561_01 : halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_0RC0RE_0RF0RA_---1LG_1LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42618499). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70372380376 ops=42831309 p=12 *)
Lemma bsim_561_02 : halts (TM_from_str "1RB1LF_1LC1RB_0LE0RD_1LE1RC_1LA1LD_0LE1LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42831325). vm_cast_no_check (eq_refl (Some true)). Qed.
