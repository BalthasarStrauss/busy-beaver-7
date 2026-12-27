(* BSIM7_11327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99742494308862 ops=46848624 p=12 *)
Lemma bsim_11327_00 : halts (TM_from_str "1RB0RG_1RC0LB_1LD1RF_1RC1LE_1LD0LB_0RA0RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46848640). vm_cast_no_check (eq_refl (Some true)). Qed.
