(* BSIM7_390.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62439286193 ops=31429988 p=12 *)
Lemma bsim_390_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LE0RD_1RC1RG_---0LF_1LA0LD_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31430004). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=208782259105 ops=32734206 p=12 *)
Lemma bsim_390_01 : ~ halts (TM_from_str "1RB0LF_0RC0RG_0RD0RE_1LD0LE_0LA1LE_1RF0RB_---1LC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 32734222). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=208523949125 ops=46978343 p=12 *)
Lemma bsim_390_02 : halts (TM_from_str "1RB---_1RC1RG_0LD0RD_0LA1LE_0LF1LE_1RA1LC_0RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46978359). vm_cast_no_check (eq_refl (Some true)). Qed.
