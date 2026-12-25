(* BSIM7_761.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256148677612716 ops=37969990 p=7 *)
Lemma bsim_761_00 : halts (TM_from_str "1RB1LC_0RC1LE_1LD0RB_0LE0LG_0LA1RF_0LB0LC_1LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37970006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140737605797568 ops=38027364 p=8 *)
Lemma bsim_761_01 : halts (TM_from_str "1RB1LD_1RC0RB_1RD1RE_1LA0LE_1RF0RC_0LA0RG_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38027380). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184423472030 ops=38197136 p=4 *)
Lemma bsim_761_02 : halts (TM_from_str "1RB0RA_0RC0RE_1LD1LF_1LB0LC_0RG0LC_1LG---_1RA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 38197152). vm_cast_no_check (eq_refl (Some true)). Qed.
