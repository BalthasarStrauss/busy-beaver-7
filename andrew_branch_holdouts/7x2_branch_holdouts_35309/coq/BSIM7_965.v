(* BSIM7_965.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=292060238471 ops=1828684 p=12 *)
Lemma bsim_965_00 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_1LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1828700). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=292060238471 ops=1828684 p=12 *)
Lemma bsim_965_01 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_1RG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1828700). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=234723376110 ops=1838665 p=12 *)
Lemma bsim_965_02 : halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_0LE1RF_1RC---_1RG0RC_0RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1838681). vm_cast_no_check (eq_refl (Some true)). Qed.
