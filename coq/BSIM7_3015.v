(* BSIM7_3015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94875420988165 ops=31668222 p=12 *)
Lemma bsim_3015_00 : halts (TM_from_str "1RB1LA_1LC0LC_1LD1LB_0RE1LE_1RC1RF_0RG1RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31668238). vm_cast_no_check (eq_refl (Some true)). Qed.
