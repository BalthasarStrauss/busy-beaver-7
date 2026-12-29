(* BSIM7_930.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343367243 ops=1568933 p=12 *)
Lemma bsim_930_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA0RA_1LD1LF_0LE1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342726635 ops=1568933 p=12 *)
Lemma bsim_930_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1LD1LF_0LE0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342726635 ops=1568933 p=12 *)
Lemma bsim_930_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1LD1LF_0LE1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.
