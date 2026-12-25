(* BSIM7_750.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70297865032 ops=33532494 p=12 *)
Lemma bsim_750_00 : halts (TM_from_str "1RB1LE_1RC0RA_1RD0LD_0LA0RF_0LB0LF_1LG0RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33532510). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=73696769872605 ops=33605834 p=12 *)
Lemma bsim_750_01 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_0LG1LC_0RC1LC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92120988103790 ops=33605834 p=12 *)
Lemma bsim_750_02 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC0LE_1LF0RE_0RC0RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605850). vm_cast_no_check (eq_refl (Some true)). Qed.
