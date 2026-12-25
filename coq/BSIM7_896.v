(* BSIM7_896.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80792499092282 ops=35666304 p=12 *)
Lemma bsim_896_00 : halts (TM_from_str "1RB0RD_1LB0RC_0RE1LD_1LC0LD_0RF1RE_1RA0RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666320). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=187878428871 ops=36453833 p=4 *)
Lemma bsim_896_01 : halts (TM_from_str "1RB---_1LC1LF_0LD0LB_1RE1LD_0RF0LE_0RG0LA_1RB0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36453849). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=196296733681976 ops=36661796 p=9 *)
Lemma bsim_896_02 : halts (TM_from_str "1RB0LF_0RC---_1RD0LD_1RE1RC_0RF1RB_1LG0RD_0LA1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 36661812). vm_cast_no_check (eq_refl (Some true)). Qed.
