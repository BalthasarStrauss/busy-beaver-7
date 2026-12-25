(* BSIM7_821.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13453242709892 ops=36098708 p=9 *)
Lemma bsim_821_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RC_1LE1RB_0LA1LE_0RG1RD_---1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36098724). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51082387032810 ops=36536153 p=12 *)
Lemma bsim_821_01 : halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE0LD_0RA0LF_0RB1RC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36536169). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=88810323545 ops=36629130 p=8 *)
Lemma bsim_821_02 : ~ halts (TM_from_str "1RB1LF_1LC1RE_0LF0LD_1LA1LE_1RB1RF_0RB0LG_---1LD") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 36629146). vm_cast_no_check (eq_refl (Some false)). Qed.
