(* BSIM7_356.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10148918047 ops=685101 p=6 *)
Lemma bsim_356_00 : halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB0RE_0LG1RF_1RA0LG_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 685117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10148918047 ops=685101 p=6 *)
Lemma bsim_356_01 : halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB0RE_1LG1RF_1RA0LG_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 685117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10148918047 ops=685102 p=6 *)
Lemma bsim_356_02 : halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB0RE_0RG1RF_1RA0LG_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 685118). vm_cast_no_check (eq_refl (Some true)). Qed.
