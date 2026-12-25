(* BSIM7_051.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 51) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427175659698 ops=48743248 p=12 *)
Lemma bsim_051_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RG1LD_0LE---_0LF1LC_0LB0RG_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427194026654 ops=48743248 p=12 *)
Lemma bsim_051_01 : halts (TM_from_str "1RB1LA_1LC0RG_0RA1LD_0LE---_0LF1LC_0LB0RA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=768828735534 ops=48743248 p=12 *)
Lemma bsim_051_02 : halts (TM_from_str "1RB1LC_1LA0RF_0LD---_0LE1RF_0LB0RA_0LG0RF_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
