(* BSIM7_609.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215094222750 ops=61691565 p=12 *)
Lemma bsim_609_00 : halts (TM_from_str "1RB1RG_0RC0LD_1RD1RC_1LB1LE_---0RF_0LA1LG_1LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61691581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=165451005330 ops=61879580 p=12 *)
Lemma bsim_609_01 : halts (TM_from_str "1RB1RD_1LC1LD_1RE1LA_1RF0LB_---0RC_1LG1RD_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61879596). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=179139966123 ops=62041154 p=12 *)
Lemma bsim_609_02 : halts (TM_from_str "1RB1RG_1LC1LE_0LD0LB_1LA1LG_0LF1RE_---1LG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62041170). vm_cast_no_check (eq_refl (Some true)). Qed.
