(* BSIM7_308.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15910620384 ops=605564 p=12 *)
Lemma bsim_308_00 : halts (TM_from_str "1RB---_1LB0LC_1LD0RF_1LE1LG_1RC0LB_0RC1RF_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 605580). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17074369564 ops=612726 p=10 *)
Lemma bsim_308_01 : halts (TM_from_str "1RB---_1LC0RB_0LD1LC_0RA1LE_0LF0RA_0LG0LC_1RA1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 612742). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17074369565 ops=612726 p=10 *)
Lemma bsim_308_02 : halts (TM_from_str "1RB---_1LC0RB_0LD1LC_0RA1LE_0LF1LD_0LG0LC_1RA1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 612742). vm_cast_no_check (eq_refl (Some true)). Qed.
