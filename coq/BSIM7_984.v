(* BSIM7_984.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91623449059008 ops=31509899 p=7 *)
Lemma bsim_984_00 : halts (TM_from_str "1RB0LF_1LC1RD_1LA0RC_0RE1LC_0LC0LD_0LD0LG_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=452044044893 ops=31827751 p=9 *)
Lemma bsim_984_01 : halts (TM_from_str "1RB1LA_1RC0LB_1LD0RG_0RA1LE_1RF0RA_---1RC_0RD0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31827767). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=55319410923834 ops=31970350 p=7 *)
Lemma bsim_984_02 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0RE0RB_0RF1RD_1RG---_1RA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31970366). vm_cast_no_check (eq_refl (Some true)). Qed.
