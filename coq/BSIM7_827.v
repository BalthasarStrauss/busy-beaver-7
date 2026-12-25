(* BSIM7_827.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509448265232 ops=38984366 p=6 *)
Lemma bsim_827_00 : halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RE0LB_1LB0RC_0LF0RA_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38984382). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=162503249026751 ops=39344168 p=12 *)
Lemma bsim_827_01 : halts (TM_from_str "1RB0LD_1LC0RE_0RD1RC_1LA0LD_1RF1RG_1RD0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39344184). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120175417276514 ops=39450456 p=10 *)
Lemma bsim_827_02 : halts (TM_from_str "1RB1LA_1LA1LC_0RD0LD_1LE1RF_1RF1LG_1LC0RF_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39450472). vm_cast_no_check (eq_refl (Some true)). Qed.
