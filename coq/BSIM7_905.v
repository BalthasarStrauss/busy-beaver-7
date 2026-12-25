(* BSIM7_905.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=209213444045625 ops=42318722 p=12 *)
Lemma bsim_905_00 : halts (TM_from_str "1RB1LF_0LC0LE_0RA1LD_1LB1RG_0RB0LF_1RA0LD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42318738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131656562275883 ops=42344220 p=6 *)
Lemma bsim_905_01 : halts (TM_from_str "1RB0RB_0RC1RG_1LD0RB_0RE---_1RA1LF_0LE0LF_0RF0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42344236). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163550254373 ops=42570279 p=12 *)
Lemma bsim_905_02 : halts (TM_from_str "1RB---_1LC0RG_0LE0RD_1LF1LB_1LD1RB_1RG0LA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
