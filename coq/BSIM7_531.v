(* BSIM7_531.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90299264901 ops=26431543 p=12 *)
Lemma bsim_531_00 : halts (TM_from_str "1RB0LF_1RC1LC_1LD0LG_1RE1LD_---1RA_0RB1LA_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26431559). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54201821543 ops=26433871 p=12 *)
Lemma bsim_531_01 : halts (TM_from_str "1RB1LF_0RC1RB_0LD1RG_1LE1LB_---0LF_1LA0RD_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72234646045 ops=26433871 p=12 *)
Lemma bsim_531_02 : halts (TM_from_str "1RB1LF_0RC1RB_0LD1RG_1LE1RG_---0LF_1LA0RD_0RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
