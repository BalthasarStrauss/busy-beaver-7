(* BSIM7_785.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215465507929 ops=1526277 p=12 *)
Lemma bsim_785_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1LE1RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184685613379 ops=1526277 p=12 *)
Lemma bsim_785_01 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1RA1RD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184685613381 ops=1526277 p=12 *)
Lemma bsim_785_02 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1RA1RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
