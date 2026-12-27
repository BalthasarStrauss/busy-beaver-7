(* BSIM7_2765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51390054786 ops=32438953 p=12 *)
Lemma bsim_2765_00 : halts (TM_from_str "1RB1LC_0RC1LG_1RD0LA_0LE1RC_0LB0RF_1LE0LC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32438969). vm_cast_no_check (eq_refl (Some true)). Qed.
