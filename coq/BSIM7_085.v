(* BSIM7_085.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 85) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=755895972431 ops=79990949 p=12 *)
Lemma bsim_085_00 : halts (TM_from_str "1RB1LB_1RC1LG_0RD1RA_1RE---_1LF0RE_0RA1LF_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79990965). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=607790057009942 ops=80626243 p=8 *)
Lemma bsim_085_01 : halts (TM_from_str "1RB0LC_1LC1LF_1LA0RD_1RC0RE_1RD0LG_0LE0RE_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 80626259). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=465671457607 ops=80954436 p=12 *)
Lemma bsim_085_02 : halts (TM_from_str "1RB1RC_1LB1LC_1RA0LD_---1LE_0LG0LF_1RA0RG_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 80954452). vm_cast_no_check (eq_refl (Some true)). Qed.
