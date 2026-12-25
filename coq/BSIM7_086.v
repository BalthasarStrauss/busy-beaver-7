(* BSIM7_086.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 86) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=533039965262885 ops=81158469 p=10 *)
Lemma bsim_086_00 : halts (TM_from_str "1RB1RD_1RC0RA_0LA0RB_1LE0RF_1RF0LE_0RG---_0LD1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 81158485). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=498314180497 ops=81254398 p=12 *)
Lemma bsim_086_01 : halts (TM_from_str "1RB1LD_1LC1LG_1RE1RA_1LE0LB_0LF1RC_---1RA_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 81254414). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70262698311597 ops=81328115 p=10 *)
Lemma bsim_086_02 : halts (TM_from_str "1RB0RD_0LC0RA_1LD1LC_1LA0LE_1LF1LG_1RA1RC_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 81328131). vm_cast_no_check (eq_refl (Some true)). Qed.
