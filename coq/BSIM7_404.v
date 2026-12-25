(* BSIM7_404.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516772 ops=34342108 p=7 *)
Lemma bsim_404_00 : halts (TM_from_str "1RB---_1LC0RG_1RB1LD_0LE1RF_0RF0RC_1RB0LF_0RD1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163502052183 ops=42570279 p=12 *)
Lemma bsim_404_01 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE1RB_1LF1LB_1RA1LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=347823928797472 ops=63552785 p=12 *)
Lemma bsim_404_02 : halts (TM_from_str "1RB0LD_0RC1RE_1LD0RE_1LA0LA_0RF1LG_1LB1RF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63552801). vm_cast_no_check (eq_refl (Some true)). Qed.
