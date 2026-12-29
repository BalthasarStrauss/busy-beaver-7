(* BSIM7_052.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 52) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625139 ops=326003 p=12 *)
Lemma bsim_052_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625138 ops=326003 p=12 *)
Lemma bsim_052_01 : halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RF0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625144 ops=326003 p=12 *)
Lemma bsim_052_02 : halts (TM_from_str "1RB0RC_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
