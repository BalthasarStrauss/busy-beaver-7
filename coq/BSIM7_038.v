(* BSIM7_038.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 38) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106069244763 ops=39818487 p=12 *)
Lemma bsim_038_00 : halts (TM_from_str "1RB1RF_1LC0RF_0LD1LD_1RE0LC_1RA1RB_0LG0RD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39818503). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107572571021467 ops=39932304 p=7 *)
Lemma bsim_038_01 : halts (TM_from_str "1RB1RG_1LC1LE_1RA1RD_0LF0LB_1LD0RE_1LB1RF_---1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39932320). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131196817527831 ops=40335428 p=12 *)
Lemma bsim_038_02 : halts (TM_from_str "1RB1RD_1RC0RE_0LC0LD_1RB1LE_1LF1LC_1RG---_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40335444). vm_cast_no_check (eq_refl (Some true)). Qed.
