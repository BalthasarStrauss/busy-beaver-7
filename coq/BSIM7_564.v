(* BSIM7_564.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=260546044235 ops=45577124 p=12 *)
Lemma bsim_564_00 : halts (TM_from_str "1RB0RG_1RC1LD_1LB0LF_---1LE_1LC1LA_1LD1RB_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45577140). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=157847158311 ops=45723112 p=10 *)
Lemma bsim_564_01 : halts (TM_from_str "1RB0LG_1LC1LE_1RE1LD_0LB---_1RF0RC_1LA1RE_0RA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45723128). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=201262274724 ops=46108588 p=12 *)
Lemma bsim_564_02 : halts (TM_from_str "1RB0RB_1LC---_1LG1LD_1LE1RG_0RF0LD_0RA1RF_0LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46108604). vm_cast_no_check (eq_refl (Some true)). Qed.
