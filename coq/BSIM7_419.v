(* BSIM7_419.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098568834667 ops=41728003 p=12 *)
Lemma bsim_419_00 : halts (TM_from_str "1RB1RA_0RC1RG_0LD---_1LE1RB_1RD1LF_1LE0LE_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41728019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=254730451750133 ops=46794744 p=9 *)
Lemma bsim_419_01 : halts (TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0LA_1RB1RF_1RB0RG_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46794760). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=125529490156 ops=48019562 p=12 *)
Lemma bsim_419_02 : ~ halts (TM_from_str "1RB1LB_1LC1RG_---1LD_1RE1LC_0LG0LF_1RA1LE_0RG1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 48019578). vm_cast_no_check (eq_refl (Some false)). Qed.
