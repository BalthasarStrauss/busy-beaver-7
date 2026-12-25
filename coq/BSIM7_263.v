(* BSIM7_263.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=804301778292 ops=76711803 p=12 *)
Lemma bsim_263_00 : halts (TM_from_str "1RB0RE_1LC1RF_1LE1LD_0LB0LA_1RA0LC_0RG1RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 76711819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1056631519450260 ops=93183668 p=8 *)
Lemma bsim_263_01 : halts (TM_from_str "1RB0LG_0LC0RA_---1RD_1RE0LG_1RF1RB_1LG0RA_1LD1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 93183684). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=441046713021745 ops=93430081 p=12 *)
Lemma bsim_263_02 : halts (TM_from_str "1RB0RG_0LC0RC_1RF1RD_0RE---_1LF0RC_1LA0RG_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 93430097). vm_cast_no_check (eq_refl (Some true)). Qed.
