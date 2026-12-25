(* BSIM7_023.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 23) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71393938544316 ops=30063306 p=12 *)
Lemma bsim_023_00 : halts (TM_from_str "1RB0LB_0LC1RG_1LF1LD_0RE1LG_---1LB_1LA0LD_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30063322). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65128426466 ops=30074116 p=12 *)
Lemma bsim_023_01 : halts (TM_from_str "1RB1LG_1RC1RA_0LD1RE_0LA1LD_0RF0LF_---1RA_0RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30074132). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=462633387893 ops=30285801 p=4 *)
Lemma bsim_023_02 : halts (TM_from_str "1RB1LD_1RC0RG_1LD0LE_0LB0LA_0RC0RF_1RB---_0RD1RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 30285817). vm_cast_no_check (eq_refl (Some true)). Qed.
