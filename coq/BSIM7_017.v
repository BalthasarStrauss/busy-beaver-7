(* BSIM7_017.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54259831029 ops=26183466 p=12 *)
Lemma bsim_017_00 : halts (TM_from_str "1RB1RF_1LC0RD_1RD1LB_1LG0LE_0RA1RE_1RC0LB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26183482). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61533140167 ops=26317427 p=12 *)
Lemma bsim_017_01 : halts (TM_from_str "1RB0RC_0RC1RA_1LC1LD_0LE1LD_1LF1LA_0RG0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26317443). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67547750259524 ops=26803983 p=12 *)
Lemma bsim_017_02 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0RA_1RB1LF_0LB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.
