(* BSIM7_068.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 68) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625144 ops=326003 p=12 *)
Lemma bsim_068_00 : halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625146 ops=326003 p=12 *)
Lemma bsim_068_01 : halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625162 ops=326003 p=12 *)
Lemma bsim_068_02 : halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
