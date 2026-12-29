(* BSIM7_528.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12160892495 ops=1054915 p=6 *)
Lemma bsim_528_00 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RE1LE_1LF0LA_1LD0LG_1LA1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1054931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15200371025 ops=1054915 p=6 *)
Lemma bsim_528_01 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RE1LE_1LF0LA_1LD1LG_1LA1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1054931). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49392272676 ops=1055982 p=12 *)
Lemma bsim_528_02 : halts (TM_from_str "1RB0LE_1LC1LA_1LB1RD_0RC0RD_1LF0RG_0LA0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1055998). vm_cast_no_check (eq_refl (Some true)). Qed.
