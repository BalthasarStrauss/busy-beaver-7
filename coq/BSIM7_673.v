(* BSIM7_673.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3411359312070 ops=21125897 p=12 *)
Lemma bsim_673_00 : halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_1RE0RE_1LA0LA_1LA0LD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21125913). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43283930236002 ops=21135809 p=12 *)
Lemma bsim_673_01 : halts (TM_from_str "1RB---_0RC0LE_1RD0RG_0RE0RB_1LE1RF_1RA0LF_0RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21135825). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36565937138644 ops=21347513 p=12 *)
Lemma bsim_673_02 : halts (TM_from_str "1RB0RE_1LC0LB_0RD0LB_1RA1LD_1RF0LG_0RD1RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21347529). vm_cast_no_check (eq_refl (Some true)). Qed.
