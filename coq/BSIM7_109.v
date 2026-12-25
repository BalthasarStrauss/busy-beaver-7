(* BSIM7_109.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37898761147 ops=21086531 p=12 *)
Lemma bsim_109_00 : halts (TM_from_str "1RB1LD_1RC0RC_0RD1RA_0LE0LA_0LF1LE_1LG1LE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21086547). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8936632328830 ops=23570710 p=12 *)
Lemma bsim_109_01 : halts (TM_from_str "1RB0LD_1RC0RB_0LA0RG_1RG0LE_1LF0RE_1LC---_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39423099924 ops=23996355 p=12 *)
Lemma bsim_109_02 : halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_0LG0RE_0RF1RB_---1LD_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996371). vm_cast_no_check (eq_refl (Some true)). Qed.
