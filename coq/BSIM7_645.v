(* BSIM7_645.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=41461085040 ops=25707930 p=8 *)
Lemma bsim_645_00 : ~ halts (TM_from_str "1RB0RF_1RC0RB_1LD0LG_---0LE_1RF1RC_1RA1RE_1LA1LC") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 25707946). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=24502721533 ops=25772289 p=8 *)
Lemma bsim_645_01 : halts (TM_from_str "1RB0RC_0LC0LA_1RE1LD_0LC0LF_0RA0RD_0LD1LG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25772305). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57637928793 ops=26063272 p=6 *)
Lemma bsim_645_02 : halts (TM_from_str "1RB---_0LC1LE_1RD1LD_1LB1LG_0LF0RE_1RA0RD_0LB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26063288). vm_cast_no_check (eq_refl (Some true)). Qed.
