(* BSIM7_489.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8039658561095 ops=37480606 p=12 *)
Lemma bsim_489_00 : halts (TM_from_str "1RB0LB_0RC1LF_1LD0RF_1LE---_0LF1LC_1LG0RB_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37480622). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=281475161261837 ops=39213394 p=12 *)
Lemma bsim_489_01 : halts (TM_from_str "1RB0RD_1LC0RG_1RD1LC_1RA0LE_0LF1LD_0RA1RC_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39213410). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21966776066094 ops=41220673 p=12 *)
Lemma bsim_489_02 : halts (TM_from_str "1RB0RE_1LC0LC_1LD1LB_1RA0LE_0RA0LF_1RE0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41220689). vm_cast_no_check (eq_refl (Some true)). Qed.
