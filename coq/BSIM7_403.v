(* BSIM7_403.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103574339508603 ops=34342108 p=7 *)
Lemma bsim_403_00 : halts (TM_from_str "1RB0LF_1LC1RE_0LD0LD_1LA---_0RC1LG_0LE1LD_0RF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=333081465576 ops=45135820 p=12 *)
Lemma bsim_403_01 : halts (TM_from_str "1RB---_0LC0RF_1LG1LD_1RC0LE_1LF0LF_1LB0RG_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45135836). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71030710010 ops=49552874 p=8 *)
Lemma bsim_403_02 : halts (TM_from_str "1RB0LC_1RC1RG_1LD1LA_0LA1LE_1RA0RF_1RB1RC_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 49552890). vm_cast_no_check (eq_refl (Some true)). Qed.
