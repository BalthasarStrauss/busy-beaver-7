(* BSIM7_878.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33773768385 ops=27626600 p=8 *)
Lemma bsim_878_00 : halts (TM_from_str "1RB0RD_1LB0RC_0RF1LD_1LA1LE_0LC---_0LD0RG_1RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27626616). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185614262334 ops=27725571 p=9 *)
Lemma bsim_878_01 : halts (TM_from_str "1RB0RC_0RC1LA_1RD0LE_1LB1RF_1LC0LE_0RG---_0RB1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27725587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61809219121 ops=27876771 p=12 *)
Lemma bsim_878_02 : halts (TM_from_str "1RB1RA_1LC1RE_1LD1LB_1RA1RF_0LF0RB_---1LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27876787). vm_cast_no_check (eq_refl (Some true)). Qed.
