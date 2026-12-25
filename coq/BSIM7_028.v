(* BSIM7_028.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 28) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56979206784553 ops=33017427 p=12 *)
Lemma bsim_028_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA1RF_---1LE_0LA0LE_0LG1RG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33017443). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51082608864964 ops=33274042 p=12 *)
Lemma bsim_028_01 : halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LA_0RF0RE_0LB1RE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33274058). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39069609439 ops=34101853 p=12 *)
Lemma bsim_028_02 : halts (TM_from_str "1RB0LB_1LA1LC_1LA1RD_1LF1RE_0RD0RB_0LG1LF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34101869). vm_cast_no_check (eq_refl (Some true)). Qed.
