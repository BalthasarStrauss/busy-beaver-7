(* BSIM7_388.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_388_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA1LG_1RF0RE_1LA0RB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_388_01 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_1RE0LE_1RB---_1RG0RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025473290 ops=706632 p=12 *)
Lemma bsim_388_02 : halts (TM_from_str "1RB---_1LC0RA_1RE1LD_0LC0LD_1LF1RB_0RG1RF_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706648). vm_cast_no_check (eq_refl (Some true)). Qed.
