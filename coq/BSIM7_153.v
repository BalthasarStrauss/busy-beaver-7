(* BSIM7_153.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30276902414102 ops=22064920 p=12 *)
Lemma bsim_153_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LA1LE_0LA0RG_0RA---_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22064936). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13968415678217 ops=41171167 p=12 *)
Lemma bsim_153_01 : halts (TM_from_str "1RB1LD_0RC1RE_1RD---_1LE1RG_1RA1RF_0RE0LA_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41171183). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=57226955547 ops=44429535 p=12 *)
Lemma bsim_153_02 : ~ halts (TM_from_str "1RB1RF_1LC0RE_1RB0LD_1RE0LE_1RA1LC_0RG1RC_0LD---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 44429551). vm_cast_no_check (eq_refl (Some false)). Qed.
