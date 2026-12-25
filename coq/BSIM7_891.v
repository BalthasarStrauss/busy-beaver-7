(* BSIM7_891.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209222773229 ops=33210915 p=12 *)
Lemma bsim_891_00 : halts (TM_from_str "1RB0LF_1RC0RA_0RD1RG_1RE---_1LA1LB_1LE0RD_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33210931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47450671599112 ops=33658019 p=12 *)
Lemma bsim_891_01 : halts (TM_from_str "1RB---_1LC0RB_1RD0LD_1LE0LF_1RB1LG_0LC0RA_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33658035). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80009401749374 ops=33709633 p=7 *)
Lemma bsim_891_02 : halts (TM_from_str "1RB1RE_1LC1LE_0RG1LD_1RA0LD_---0RF_1RA1RC_1RD0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33709649). vm_cast_no_check (eq_refl (Some true)). Qed.
