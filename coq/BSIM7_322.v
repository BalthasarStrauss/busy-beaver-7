(* BSIM7_322.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 322) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29733565762515 ops=40496479 p=8 *)
Lemma bsim_322_00 : halts (TM_from_str "1RB1LE_0RC1RE_1RD0LA_1LB1RF_0LA1LE_1RG0RD_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=145484703888158 ops=41161927 p=12 *)
Lemma bsim_322_01 : halts (TM_from_str "1RB1LF_0RC0RA_1LD0LD_1LE---_0LG0LF_0LB0LG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41161943). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=490890565840790 ops=56190694 p=8 *)
Lemma bsim_322_02 : halts (TM_from_str "1RB0LE_1LC1RC_1LD0RB_0LG1LA_0RF1LE_1LA1RD_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 56190710). vm_cast_no_check (eq_refl (Some true)). Qed.
