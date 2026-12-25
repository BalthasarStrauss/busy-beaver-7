(* BSIM7_162.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15727942686879 ops=20266886 p=10 *)
Lemma bsim_162_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD1RB_1RE1LD_1RB0LF_---1LG_0LA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20266902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28944970212409 ops=20681370 p=12 *)
Lemma bsim_162_01 : halts (TM_from_str "1RB1RD_1LC0LB_1RA0LB_0RE1RD_0RF0LF_0RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20681386). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598075076792 ops=48110405 p=12 *)
Lemma bsim_162_02 : halts (TM_from_str "1RB0LC_1LA1RD_0LD---_0LE0RE_0LB0RF_1RG1RD_0RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
