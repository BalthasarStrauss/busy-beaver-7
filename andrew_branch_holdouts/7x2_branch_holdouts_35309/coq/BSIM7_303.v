(* BSIM7_303.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931697 ops=573823 p=8 *)
Lemma bsim_303_00 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_------") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573839). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19553290142 ops=578606 p=12 *)
Lemma bsim_303_01 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 578622). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19553290142 ops=578606 p=12 *)
Lemma bsim_303_02 : halts (TM_from_str "1RB1RA_1RC1RF_1LD---_1RB1LE_1LD0LE_0RG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 578622). vm_cast_no_check (eq_refl (Some true)). Qed.
