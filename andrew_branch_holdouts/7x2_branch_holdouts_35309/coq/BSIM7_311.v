(* BSIM7_311.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32747220410 ops=619123 p=12 *)
Lemma bsim_311_00 : halts (TM_from_str "1RB1LA_0LC0LE_1LA1RD_1RC0RD_---1LF_0LA1LG_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 619139). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=4316416595 ops=621283 p=4 *)
Lemma bsim_311_01 : ~ halts (TM_from_str "1RB0LB_0RC---_1LC0RD_0LA1RE_1LF1RC_1LG0LE_1LD1LE") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 621299). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=12218777147 ops=622775 p=12 *)
Lemma bsim_311_02 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LD0RF_1RE0RF_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.
