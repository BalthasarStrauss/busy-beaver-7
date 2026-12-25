(* BSIM7_941.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=37954462867 ops=30255872 p=12 *)
Lemma bsim_941_00 : ~ halts (TM_from_str "1RB1RE_1LC0LD_1RB0LB_1RF1LE_1LD0RA_---1RG_0LC0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 30255888). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=67172963768052 ops=30436046 p=10 *)
Lemma bsim_941_01 : halts (TM_from_str "1RB0LB_1LC1RF_1LG0LD_1LE0LB_0RB---_1LA0RF_0RB1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30436062). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76623802380922 ops=30718661 p=12 *)
Lemma bsim_941_02 : halts (TM_from_str "1RB1LC_1LA1LD_1LB---_1RG1LE_1RF0LB_1RE1LF_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718677). vm_cast_no_check (eq_refl (Some true)). Qed.
