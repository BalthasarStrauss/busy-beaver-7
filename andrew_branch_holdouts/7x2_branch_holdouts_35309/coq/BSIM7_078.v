(* BSIM7_078.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 78) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22481088490 ops=366010 p=12 *)
Lemma bsim_078_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 366026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13805662586 ops=366046 p=12 *)
Lemma bsim_078_01 : halts (TM_from_str "1RB---_1LC0RB_1RD0LD_1LE1RB_1LF1LG_1LB1RD_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 366062). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21343603627 ops=366379 p=12 *)
Lemma bsim_078_02 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RB_1LE0RC_1LF---_1LG0LC_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 366395). vm_cast_no_check (eq_refl (Some true)). Qed.
