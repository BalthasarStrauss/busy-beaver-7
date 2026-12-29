(* BSIM7_548.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65157254694 ops=1100418 p=12 *)
Lemma bsim_548_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100434). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65157254700 ops=1100418 p=12 *)
Lemma bsim_548_01 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100434). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65157254696 ops=1100418 p=12 *)
Lemma bsim_548_02 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100434). vm_cast_no_check (eq_refl (Some true)). Qed.
