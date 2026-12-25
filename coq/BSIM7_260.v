(* BSIM7_260.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225733169572651 ops=66802982 p=12 *)
Lemma bsim_260_00 : halts (TM_from_str "1RB---_0RC0RF_1LD1RD_1RE0LD_1LF0LE_1RG0LE_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66802998). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=332435715456139 ops=83810581 p=12 *)
Lemma bsim_260_01 : halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LF_0LB0LA_0LG---_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83810597). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=939785332463606 ops=83820844 p=12 *)
Lemma bsim_260_02 : halts (TM_from_str "1RB1LG_1LC0RA_0LD1LC_1LE0LD_0LF0LA_1RG1LB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83820860). vm_cast_no_check (eq_refl (Some true)). Qed.
