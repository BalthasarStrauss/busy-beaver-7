(* BSIM7_556.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=161499850660 ops=38803425 p=12 *)
Lemma bsim_556_00 : halts (TM_from_str "1RB0LF_1LC1RF_1LA1RD_1RB1LE_0RC0LB_0RB0LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38803441). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=163410960299 ops=38877070 p=12 *)
Lemma bsim_556_01 : halts (TM_from_str "1RB1LA_1LC1RC_0RA0LD_1LE1LC_0RF0LA_1RG1RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38877086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=163410960331 ops=38877071 p=12 *)
Lemma bsim_556_02 : halts (TM_from_str "1RB1LA_1LC1RC_0RA0LD_1LE1LC_0RF0LG_0RB1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38877087). vm_cast_no_check (eq_refl (Some true)). Qed.
