(* BSIM7_602.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128483421726 ops=1413997 p=12 *)
Lemma bsim_602_00 : halts (TM_from_str "1RB0RC_0LC1RA_1LF1LD_1RE1LF_0RC0RE_0LA0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414013). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128483421726 ops=1413997 p=12 *)
Lemma bsim_602_01 : halts (TM_from_str "1RB0RC_0LC1RF_1LF1LD_1RE1LF_0RC0RE_0LA0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414013). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45354560326 ops=1435767 p=6 *)
Lemma bsim_602_02 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_0LE1LE_1LF0RG_1LB0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1435783). vm_cast_no_check (eq_refl (Some true)). Qed.
