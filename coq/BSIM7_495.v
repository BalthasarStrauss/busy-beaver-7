(* BSIM7_495.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19532180671543 ops=74382613 p=12 *)
Lemma bsim_495_00 : halts (TM_from_str "1RB1LA_1LC0RE_1RB0LD_1RC0LC_1RF1RA_1RA0RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74382629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=358248915433108 ops=77927310 p=12 *)
Lemma bsim_495_01 : halts (TM_from_str "1RB1LA_0LC0LC_1LD1LB_1LE1LG_1RF0RE_1LA1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77927326). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158730806374 ops=78788705 p=12 *)
Lemma bsim_495_02 : halts (TM_from_str "1RB1RG_1RC0RD_1LD0RF_1RB1LE_0LD0LB_1RG0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78788721). vm_cast_no_check (eq_refl (Some true)). Qed.
