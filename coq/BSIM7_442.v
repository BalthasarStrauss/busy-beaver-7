(* BSIM7_442.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91292049688545 ops=39060498 p=12 *)
Lemma bsim_442_00 : halts (TM_from_str "1RB0LD_1RC---_1LA1RD_0RF1LE_0LD1LE_1RG0LC_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39060514). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12070363322108 ops=39795840 p=12 *)
Lemma bsim_442_01 : halts (TM_from_str "1RB0RB_0LC0RA_1LE1LD_1LC1LG_0LF1LB_1LA1LC_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39795856). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131972627290762 ops=41253564 p=12 *)
Lemma bsim_442_02 : halts (TM_from_str "1RB0RE_0LB0RC_1LD0LG_1LE---_1RA1RF_0LG0LC_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41253580). vm_cast_no_check (eq_refl (Some true)). Qed.
