(* BSIM7_224.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10818359567 ops=490647 p=8 *)
Lemma bsim_224_00 : halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_0RA1LE_1LF0LE_0LC---_1RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359577 ops=490647 p=8 *)
Lemma bsim_224_01 : halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_0RA1LE_1LF0LE_0LC---_1RD0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359568 ops=490647 p=8 *)
Lemma bsim_224_02 : halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_0RA1LE_1LF0LE_0LC---_1RG0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490663). vm_cast_no_check (eq_refl (Some true)). Qed.
