(* BSIM7_613.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153908121130 ops=1486253 p=12 *)
Lemma bsim_613_00 : halts (TM_from_str "1RB1RA_1RC0LG_1LD0RF_0RA0LE_0RA1LF_0LE1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=130632619697 ops=1496081 p=12 *)
Lemma bsim_613_01 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1496097). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=130632619697 ops=1496081 p=12 *)
Lemma bsim_613_02 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RF0RC_1RB0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1496097). vm_cast_no_check (eq_refl (Some true)). Qed.
