(* BSIM7_586.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162898379164 ops=1281269 p=12 *)
Lemma bsim_586_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_0LE1LA_1LF0RA_0LC1LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1281285). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=4490009777 ops=1288116 p=2 *)
Lemma bsim_586_01 : ~ halts (TM_from_str "1RB0RB_1LC0RA_1LE0LD_1LC1LF_1RA0LB_1LC1LG_0RF---") c0.
Proof. apply (accel_nonhalts _ 2 (N.to_nat 200000) 1288132). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=107188844311 ops=1296275 p=10 *)
Lemma bsim_586_02 : halts (TM_from_str "1RB0LC_1LA0RD_1RA1LF_1RE0RE_0RF0LG_0LC1RA_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 1296291). vm_cast_no_check (eq_refl (Some true)). Qed.
