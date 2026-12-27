(* BSIM7_4504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32986658672 ops=20044110 p=12 *)
Lemma bsim_4504_00 : halts (TM_from_str "1RB1LC_0LC0RE_1LE0RD_1LB1RF_1RA1RG_0RD1RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20044126). vm_cast_no_check (eq_refl (Some true)). Qed.
