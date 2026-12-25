(* BSIM7_990.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42799442835780 ops=34408435 p=12 *)
Lemma bsim_990_00 : halts (TM_from_str "1RB0RD_0RC0RE_1RD1RA_1RE0RA_1LF1RG_1RD0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34408451). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76777927724489 ops=34568095 p=12 *)
Lemma bsim_990_01 : halts (TM_from_str "1RB0RC_0LC---_1LC1RD_1LE1RE_1LA0RF_1RA0LG_1LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34568111). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=103079217457 ops=34603111 p=10 *)
Lemma bsim_990_02 : halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_1LF1RE_---1RD_0RD1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34603127). vm_cast_no_check (eq_refl (Some true)). Qed.
