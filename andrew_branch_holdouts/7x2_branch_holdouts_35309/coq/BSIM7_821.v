(* BSIM7_821.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900273587 ops=1547596 p=12 *)
Lemma bsim_821_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273589 ops=1547596 p=12 *)
Lemma bsim_821_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE1LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273591 ops=1547596 p=12 *)
Lemma bsim_821_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE1LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
