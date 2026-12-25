(* BSIM7_897.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12776484243373 ops=36786210 p=12 *)
Lemma bsim_897_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RE0LE_0RF0LE_0LC0RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36786226). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=170451830158921 ops=37164470 p=5 *)
Lemma bsim_897_01 : halts (TM_from_str "1RB0RD_0LC1RA_1RD1LC_1RE0LE_1RF0LB_1LG0RG_---0LA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 37164486). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20679595045394 ops=37285454 p=12 *)
Lemma bsim_897_02 : halts (TM_from_str "1RB1RG_1RC1RA_0LD1LA_---1LE_1LF1LE_0LA1LC_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37285470). vm_cast_no_check (eq_refl (Some true)). Qed.
