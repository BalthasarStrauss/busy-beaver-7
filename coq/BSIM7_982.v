(* BSIM7_982.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41408167865530 ops=31295909 p=8 *)
Lemma bsim_982_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RB_0LG1LE_0LC0LF_1LE0LA_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31295925). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61236772292162 ops=31304645 p=12 *)
Lemma bsim_982_01 : halts (TM_from_str "1RB1RG_1RC0RB_1LD1RA_0RE0LD_1LF1LA_0LC---_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304661). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65637476731 ops=31304675 p=12 *)
Lemma bsim_982_02 : halts (TM_from_str "1RB1RC_1LC1RF_0RA1LD_1LC0LE_1LA1RC_1RG0LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304691). vm_cast_no_check (eq_refl (Some true)). Qed.
