(* BSIM7_947.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115586342323323 ops=34270135 p=12 *)
Lemma bsim_947_00 : halts (TM_from_str "1RB1RG_1LC1LD_0LD1LB_1LE0RG_1LF0RC_1LA---_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34270151). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1170446378103 ops=34303922 p=6 *)
Lemma bsim_947_01 : halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB0RF_1RG1RA_1LD1RB_1RF1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 34303938). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47450663095600 ops=34366631 p=12 *)
Lemma bsim_947_02 : halts (TM_from_str "1RB0LA_1LC0RC_1RE0RD_0RB0LE_1LA1RF_0RE1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34366647). vm_cast_no_check (eq_refl (Some true)). Qed.
