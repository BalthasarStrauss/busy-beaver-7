(* BSIM7_326.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192504064217 ops=1961979 p=12 *)
Lemma bsim_326_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1961995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=192504064217 ops=1961979 p=12 *)
Lemma bsim_326_01 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1961995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=192508870511 ops=1961992 p=12 *)
Lemma bsim_326_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1962008). vm_cast_no_check (eq_refl (Some true)). Qed.
