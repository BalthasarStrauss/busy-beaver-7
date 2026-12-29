(* BSIM7_000.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 0) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=967953491 ops=141722 p=3 *)
Lemma bsim_000_00 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE0LF_0LA0LE_---1RG_1RB1LF") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=967953491 ops=141722 p=3 *)
Lemma bsim_000_01 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LG_1LE0LF_0LA0LE_---1RG_1RB1LF") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 141738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=774941880 ops=144545 p=6 *)
Lemma bsim_000_02 : halts (TM_from_str "1RB0LB_1LC0RF_0LC0LD_1RE1LC_1RA1LG_0LG1RD_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 144561). vm_cast_no_check (eq_refl (Some true)). Qed.
