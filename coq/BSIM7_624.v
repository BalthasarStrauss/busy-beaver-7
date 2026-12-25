(* BSIM7_624.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237103107569 ops=70681813 p=12 *)
Lemma bsim_624_00 : halts (TM_from_str "1RB1LD_0RC1RC_1LC0LA_1RG1LE_1LF1LD_0RG1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70681829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185478627156 ops=70908672 p=12 *)
Lemma bsim_624_01 : halts (TM_from_str "1RB0RE_1RC0LG_1LD1RB_1RA1LD_0RD1RF_---1RB_1LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70908688). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=469314985431 ops=70916320 p=12 *)
Lemma bsim_624_02 : halts (TM_from_str "1RB1LE_1RC0RA_1LD1RE_1RC1LB_0LD1RF_---0RG_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70916336). vm_cast_no_check (eq_refl (Some true)). Qed.
