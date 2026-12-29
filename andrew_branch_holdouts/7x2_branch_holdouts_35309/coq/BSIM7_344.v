(* BSIM7_344.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17679349872 ops=668699 p=12 *)
Lemma bsim_344_00 : halts (TM_from_str "1RB1RF_1RC1LF_0RD0RC_1LE1RC_0LB0RB_1LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668715). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17679069580 ops=668699 p=12 *)
Lemma bsim_344_01 : halts (TM_from_str "1RB1RF_1RC1LF_0RD0RC_1LE1RC_0LB1LE_1LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668715). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39802812042 ops=675100 p=12 *)
Lemma bsim_344_02 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675116). vm_cast_no_check (eq_refl (Some true)). Qed.
