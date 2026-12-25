(* BSIM7_843.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359400191211 ops=45093771 p=12 *)
Lemma bsim_843_00 : halts (TM_from_str "1RB0RG_0RC0LB_1LD1RC_1LB0RE_1RA1RF_1RD0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45093787). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203157403219 ops=45110055 p=12 *)
Lemma bsim_843_01 : halts (TM_from_str "1RB1LB_0LC0RD_1LA1RC_1RE1RB_1LF1RC_1LG0LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45110071). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76359390556175 ops=45122423 p=12 *)
Lemma bsim_843_02 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1LF1LE_1LA0LC_1LB1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45122439). vm_cast_no_check (eq_refl (Some true)). Qed.
