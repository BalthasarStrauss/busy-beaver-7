(* BSIM7_050.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 50) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116722365241 ops=48482073 p=12 *)
Lemma bsim_050_00 : halts (TM_from_str "1RB1LD_1RC0LE_0RD0RG_1LA0LA_---1LF_1LB0LD_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48482089). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427221401976 ops=48743248 p=12 *)
Lemma bsim_050_01 : halts (TM_from_str "1RB0RA_1LC0RA_1RF1LD_0LE---_0LF1LC_0LB1RG_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427230705288 ops=48743248 p=12 *)
Lemma bsim_050_02 : halts (TM_from_str "1RB0RA_1LC0RA_1RG1LD_0LE---_0LF0RG_0LB1RG_0LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.
