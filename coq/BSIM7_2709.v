(* BSIM7_2709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151801494550706 ops=25461374 p=12 *)
Lemma bsim_2709_00 : halts (TM_from_str "1RB0LA_1RC1LD_1LB1RF_1LE0LB_0RC0LG_1LE0RA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25461390). vm_cast_no_check (eq_refl (Some true)). Qed.
