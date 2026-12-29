(* BSIM7_2810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53320256392000 ops=24018106 p=12 *)
Lemma bsim_2810_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1LB1RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24018122). vm_cast_no_check (eq_refl (Some true)). Qed.
