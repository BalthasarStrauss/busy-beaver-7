(* BSIM7_8262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41641562369365 ops=38694837 p=12 *)
Lemma bsim_8262_00 : halts (TM_from_str "1RB0LG_1LC1LE_1LD0LB_1LE0LF_1RF0LA_---0RG_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38694853). vm_cast_no_check (eq_refl (Some true)). Qed.
