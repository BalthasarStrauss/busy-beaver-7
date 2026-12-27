(* BSIM7_762.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55926118641721 ops=38225552 p=12 *)
Lemma bsim_762_00 : halts (TM_from_str "1RB0RG_0RC0LC_1LD1RA_0LE0LD_1RF1LD_0RF1RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38225568). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66720156038949 ops=38400412 p=12 *)
Lemma bsim_762_02 : halts (TM_from_str "1RB1LA_1LC1RE_0RD0LC_0LB1RD_0RA1RF_0RG---_0LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38400428). vm_cast_no_check (eq_refl (Some true)). Qed.
