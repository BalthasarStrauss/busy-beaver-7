(* BSIM7_161.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144482978592303 ops=38010808 p=12 *)
Lemma bsim_161_00 : halts (TM_from_str "1RB1LB_1LC1RF_0LD1LC_0RE0LA_1LD1RA_---0RG_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38010824). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=170912867535513 ops=60445399 p=12 *)
Lemma bsim_161_01 : halts (TM_from_str "1RB0LF_0RC0RB_1RD1RB_1RE0LB_0LA1LE_0RG0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60445415). vm_cast_no_check (eq_refl (Some true)). Qed.
