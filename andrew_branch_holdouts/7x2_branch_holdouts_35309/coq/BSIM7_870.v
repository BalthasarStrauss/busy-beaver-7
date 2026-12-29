(* BSIM7_870.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122941504 ops=1547601 p=12 *)
Lemma bsim_870_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA1RE_0RC0RF_1RE0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682730616 ops=1547601 p=12 *)
Lemma bsim_870_01 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA1RE_1LB0RF_1RE0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718874 ops=1547610 p=12 *)
Lemma bsim_870_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD1RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547626). vm_cast_no_check (eq_refl (Some true)). Qed.
