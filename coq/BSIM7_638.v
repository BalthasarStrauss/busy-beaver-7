(* BSIM7_638.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184481150053 ops=22730682 p=10 *)
Lemma bsim_638_00 : halts (TM_from_str "1RB1RB_1RC0RA_1RD0RG_1LE0RF_1RB0LF_1LE0LE_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26696261062108 ops=22737962 p=8 *)
Lemma bsim_638_01 : halts (TM_from_str "1RB0LE_0RC1RA_1LD0RF_0LA---_1RF0LG_1RG0RF_0LB0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22737978). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4468437479816 ops=22844510 p=12 *)
Lemma bsim_638_02 : halts (TM_from_str "1RB---_1RC0LE_1LD0RE_0RF1LE_0LD0LE_1RF0RG_0RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844526). vm_cast_no_check (eq_refl (Some true)). Qed.
