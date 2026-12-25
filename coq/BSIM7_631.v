(* BSIM7_631.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760931443598 ops=20760798 p=12 *)
Lemma bsim_631_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RG0RD_1LE1LD_0LF1LA_0RA1LF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760814). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46522828223278 ops=20816241 p=9 *)
Lemma bsim_631_01 : halts (TM_from_str "1RB1RA_1LC0RF_---1LD_1LE0LD_1LA1RG_0LB0RG_0RA1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20816257). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5751075261219 ops=20870981 p=12 *)
Lemma bsim_631_02 : halts (TM_from_str "1RB1LE_0RC0RF_0LD1RG_1LA1LE_1LD0LB_1RB0RC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20870997). vm_cast_no_check (eq_refl (Some true)). Qed.
