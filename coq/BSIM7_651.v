(* BSIM7_651.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69951025602010 ops=27873429 p=10 *)
Lemma bsim_651_00 : halts (TM_from_str "1RB0RF_1LC1LD_1LA0LC_1LF1RE_0LA0RA_1RE0LG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27873445). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=222749471571475 ops=27916995 p=12 *)
Lemma bsim_651_01 : halts (TM_from_str "1RB0RC_1RC0LE_1LD0RA_0LB1RA_0LC1LF_0RF0LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27917011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18160629649683 ops=27946077 p=4 *)
Lemma bsim_651_02 : halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1RB_1LB1LA_1LC0RG_1LF0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 27946093). vm_cast_no_check (eq_refl (Some true)). Qed.
