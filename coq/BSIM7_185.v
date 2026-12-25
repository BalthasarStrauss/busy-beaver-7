(* BSIM7_185.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=844425148240298 ops=74377979 p=12 *)
Lemma bsim_185_00 : halts (TM_from_str "1RB0RE_1LB0LC_0LD1LF_1RD0RA_0RG0LB_---1RE_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74377995). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203882436330 ops=74688413 p=12 *)
Lemma bsim_185_01 : halts (TM_from_str "1RB1RE_0LC0LD_1LA1LC_1RF1LE_1RA0LD_0RG0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74688429). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203882436356 ops=74688672 p=12 *)
Lemma bsim_185_02 : halts (TM_from_str "1RB1RE_0LC1RD_1LA1LC_1LF1LE_1RA0LD_0RG1LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74688688). vm_cast_no_check (eq_refl (Some true)). Qed.
