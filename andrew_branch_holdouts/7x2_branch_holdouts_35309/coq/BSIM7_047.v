(* BSIM7_047.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 47) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13987423065 ops=316937 p=12 *)
Lemma bsim_047_00 : halts (TM_from_str "1RB0LA_1RC0RB_1LD1RE_---1LE_0LF1LA_0LG1RB_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 316953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13987423064 ops=316937 p=12 *)
Lemma bsim_047_01 : halts (TM_from_str "1RB0LA_1RC0RB_1LD1RE_---1LE_0LF1LA_0LG1RB_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 316953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13987423064 ops=316937 p=12 *)
Lemma bsim_047_02 : halts (TM_from_str "1RB0LA_1RC0RB_1LD1RE_---1LE_0LF1LA_0LG1RB_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 316953). vm_cast_no_check (eq_refl (Some true)). Qed.
