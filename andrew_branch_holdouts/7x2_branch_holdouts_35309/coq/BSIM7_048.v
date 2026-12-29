(* BSIM7_048.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 48) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13987423064 ops=316937 p=12 *)
Lemma bsim_048_00 : halts (TM_from_str "1RB0LA_1RC0RB_1LD1RE_---1LE_0LF1LA_0LG1RB_1LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 316953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16115846833 ops=317806 p=12 *)
Lemma bsim_048_01 : halts (TM_from_str "1RB---_1RC0LF_0RD1RC_1RE1LD_1RF0RF_1LB1RG_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 317822). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16115846887 ops=317808 p=12 *)
Lemma bsim_048_02 : halts (TM_from_str "1RB---_1RC0LF_0RD1RC_1RE1LD_1RF0RF_1LB1RG_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 317824). vm_cast_no_check (eq_refl (Some true)). Qed.
