(* BSIM7_2690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14771405677 ops=20280567 p=10 *)
Lemma bsim_2690_00 : halts (TM_from_str "1RB---_1LB0LC_1LD1LC_1RE0RG_0LA1RF_0LC0RD_1LB1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20280583). vm_cast_no_check (eq_refl (Some true)). Qed.
