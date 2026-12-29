(* BSIM7_127.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760016542 ops=451641 p=12 *)
Lemma bsim_127_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760016542 ops=451641 p=12 *)
Lemma bsim_127_01 : halts (TM_from_str "1RB1LD_0RC1RB_1LD1RE_0LA0LD_1LB0RF_0RE1RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760158617 ops=451641 p=12 *)
Lemma bsim_127_02 : halts (TM_from_str "1RB1LE_0LC---_0RD1RC_1LE1RF_0LA0LE_1LC0RG_0RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 451657). vm_cast_no_check (eq_refl (Some true)). Qed.
