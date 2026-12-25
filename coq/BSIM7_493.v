(* BSIM7_493.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254725195292490 ops=63569598 p=12 *)
Lemma bsim_493_00 : halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE0LC_1RD0RB_0RD0LG_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63569614). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=380891858251 ops=64082799 p=12 *)
Lemma bsim_493_01 : halts (TM_from_str "1RB0RB_0RC0LE_0RD1LA_1LB1RD_1LF1LC_1RG0RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64082815). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97181869712 ops=66488996 p=12 *)
Lemma bsim_493_02 : halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE0LA_0RF1LG_1RB1RF_0LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66489012). vm_cast_no_check (eq_refl (Some true)). Qed.
