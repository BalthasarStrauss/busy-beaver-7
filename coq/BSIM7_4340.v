(* BSIM7_4340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61621418366196 ops=30177079 p=12 *)
Lemma bsim_4340_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1LG_0LE0LA_1RF1LE_1LE0LC_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30177095). vm_cast_no_check (eq_refl (Some true)). Qed.
