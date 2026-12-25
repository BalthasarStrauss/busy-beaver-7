(* BSIM7_712.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17457783557802 ops=35802288 p=7 *)
Lemma bsim_712_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA0RG_1LA0LD_1RE0RF_0RA1RA_---0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35802304). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=89750117364639 ops=35886265 p=12 *)
Lemma bsim_712_01 : halts (TM_from_str "1RB0RA_0LC1LE_1LA0RD_1RE---_1LF1RA_0LB1LG_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35886281). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128669941101887 ops=35888781 p=12 *)
Lemma bsim_712_02 : halts (TM_from_str "1RB0RD_1RC0LE_1LD0RF_---1LE_1LA0LF_1RB0LG_0LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
