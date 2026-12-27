(* BSIM7_864.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51240350277 ops=21955289 p=12 *)
Lemma bsim_864_01 : halts (TM_from_str "1RB0RF_0RC1RA_0LD1LF_1LE1LA_1RG1LF_1LD1LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21955305). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39439564184 ops=22147701 p=12 *)
Lemma bsim_864_02 : halts (TM_from_str "1RB1RF_0RC0RE_1LD0RG_1LE1LC_1RA0LC_---1RA_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22147717). vm_cast_no_check (eq_refl (Some true)). Qed.
