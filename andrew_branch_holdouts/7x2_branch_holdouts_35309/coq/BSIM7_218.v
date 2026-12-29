(* BSIM7_218.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11719993668 ops=490646 p=8 *)
Lemma bsim_218_00 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1LG0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490662). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719993665 ops=490646 p=8 *)
Lemma bsim_218_01 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1RE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490662). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359565 ops=490646 p=8 *)
Lemma bsim_218_02 : halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_0RA1LE_1LF0LE_0LC---_0LE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490662). vm_cast_no_check (eq_refl (Some true)). Qed.
