(* BSIM7_4797.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31541763389 ops=1476804 p=12 *)
Lemma bsim_4797_00 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_0RB0RE_0RB0RF_0RG1RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31541763386 ops=1476804 p=12 *)
Lemma bsim_4797_01 : halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_0LC0LE_0LC0LF_0LG0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31541763387 ops=1476804 p=12 *)
Lemma bsim_4797_02 : halts (TM_from_str "1RB1LA_1LC0RA_0RB1LD_0LC0LE_0LC0LF_0LG0RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.
