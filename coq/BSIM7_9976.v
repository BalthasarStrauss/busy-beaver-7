(* BSIM7_9976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=385424685117070 ops=43660956 p=12 *)
Lemma bsim_9976_00 : halts (TM_from_str "1RB1RF_1RC1RG_1LD0RC_1RF0LE_1RB0LB_1LD0RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43660972). vm_cast_no_check (eq_refl (Some true)). Qed.
