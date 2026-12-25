(* BSIM7_559.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208373449964 ops=41012389 p=12 *)
Lemma bsim_559_00 : halts (TM_from_str "1RB1LC_1RC1LD_1RD0RF_1LB1LE_0LG0LA_1RD1RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41012405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=90951663233 ops=41532663 p=12 *)
Lemma bsim_559_01 : ~ halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1LE0RA_1RF1LD_1RB1RF_---1LA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 41532679). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=90951671711 ops=41533045 p=12 *)
Lemma bsim_559_02 : ~ halts (TM_from_str "1RB1RF_1LC1LE_0RD0LB_1RB1RD_---1LA_1LG0RA_1LC1LF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 41533061). vm_cast_no_check (eq_refl (Some false)). Qed.
