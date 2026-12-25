(* BSIM7_134.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54339632755 ops=26949178 p=12 *)
Lemma bsim_134_00 : halts (TM_from_str "1RB1LD_1RC1RG_1RD0RB_0RE0LA_1LE0LF_1RC1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26949194). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22364763498889 ops=32806471 p=12 *)
Lemma bsim_134_01 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RG_1LE1RA_0LA0LE_1LC0RD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32806487). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=47774114912 ops=41275635 p=12 *)
Lemma bsim_134_02 : ~ halts (TM_from_str "1RB1LA_0RC1LE_0LC0RD_1LE1RD_1LF0LA_1LG---_1RD1LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 41275651). vm_cast_no_check (eq_refl (Some false)). Qed.
