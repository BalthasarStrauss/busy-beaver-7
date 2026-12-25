(* BSIM7_927.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632999 ops=25172760 p=12 *)
Lemma bsim_927_00 : halts (TM_from_str "1RB0LD_1LC0RF_0LE0RA_1LB1RC_1LF0LD_1RB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_927_01 : halts (TM_from_str "1RB0RA_1LC0RA_0LE0RD_1LB0LD_1LF0LD_1RB1LG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301545669565 ops=25172760 p=12 *)
Lemma bsim_927_02 : halts (TM_from_str "1RB1LG_1LC0RF_0LE0RD_1LB0LD_1LA0LD_1RB0RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
