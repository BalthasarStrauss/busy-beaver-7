(* BSIM7_199.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427221641644 ops=48743248 p=12 *)
Lemma bsim_199_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE---_0LF1RG_0LB1RF_0LG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125100105225640 ops=57320810 p=12 *)
Lemma bsim_199_01 : halts (TM_from_str "1RB1RD_1LC1RF_1RD1LB_0RA1LE_---0LC_0RG0LC_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57320826). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=792822032587097 ops=78759220 p=12 *)
Lemma bsim_199_02 : halts (TM_from_str "1RB1LC_0RC1RD_0LD0RA_1LE1RF_1RA0LE_0RG---_0RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78759236). vm_cast_no_check (eq_refl (Some true)). Qed.
