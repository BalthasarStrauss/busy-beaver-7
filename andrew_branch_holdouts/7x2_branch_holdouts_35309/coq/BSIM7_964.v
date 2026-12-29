(* BSIM7_964.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58328023167 ops=1820037 p=12 *)
Lemma bsim_964_00 : halts (TM_from_str "1RB0RG_1RC1RB_1LD0RB_1LE0LE_1RD1LF_0LA0LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1820053). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=292060238471 ops=1828684 p=12 *)
Lemma bsim_964_01 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1828700). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=292060238469 ops=1828684 p=12 *)
Lemma bsim_964_02 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_1LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1828700). vm_cast_no_check (eq_refl (Some true)). Qed.
