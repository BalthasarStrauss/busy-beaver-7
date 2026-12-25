(* BSIM7_510.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783377861 ops=23227628 p=12 *)
Lemma bsim_510_00 : halts (TM_from_str "1RB1RB_1LC0RE_1RA0LD_1LE1RF_0LC1RG_0RD1LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=155263548140 ops=23301369 p=12 *)
Lemma bsim_510_01 : halts (TM_from_str "1RB0LE_1LC1LB_1RE1LD_1RA0LC_1RG1RF_0LG0RE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23301385). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26763716245 ops=23344841 p=12 *)
Lemma bsim_510_02 : halts (TM_from_str "1RB1LC_0RC1RA_0LD0LE_1LA0LG_1LC1RF_0RE0RC_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23344857). vm_cast_no_check (eq_refl (Some true)). Qed.
