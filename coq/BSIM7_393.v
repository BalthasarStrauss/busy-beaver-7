(* BSIM7_393.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203957349758 ops=74688414 p=12 *)
Lemma bsim_393_00 : halts (TM_from_str "1RB1LD_1RC0LF_1LD1LD_1LA0RE_1RF1RD_0LG1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74688430). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=204032336067 ops=74710890 p=12 *)
Lemma bsim_393_01 : halts (TM_from_str "1RB1RC_0LC---_0RE1LD_0LC1RA_1RD1LF_1LE0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74710906). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=371007490047 ops=75806621 p=12 *)
Lemma bsim_393_02 : halts (TM_from_str "1RB1RE_1RC1RG_0LD1LA_1RF1LE_1LD0LB_---1LB_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806637). vm_cast_no_check (eq_refl (Some true)). Qed.
