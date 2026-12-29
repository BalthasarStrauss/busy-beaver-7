(* BSIM7_2124.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3955453264290 ops=8659975 p=12 *)
Lemma bsim_2124_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8659991). vm_cast_no_check (eq_refl (Some true)). Qed.
