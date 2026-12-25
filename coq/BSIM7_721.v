(* BSIM7_721.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76016617850504 ops=20594056 p=12 *)
Lemma bsim_721_00 : halts (TM_from_str "1RB1RE_0LC0LE_0RE1LD_1RA0LD_1LD1RF_0RC1RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20594072). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=142215883593191 ops=20752354 p=12 *)
Lemma bsim_721_01 : halts (TM_from_str "1RB0LD_0LC0RB_1RD1LD_1LE---_1LF0RC_0LG1LA_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20752370). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34308117144 ops=20909196 p=6 *)
Lemma bsim_721_02 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RE0LD_1RF1RG_1LA0RB_---0RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20909212). vm_cast_no_check (eq_refl (Some true)). Qed.
