(* BSIM7_9441.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9441) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121016514439306 ops=42448582 p=12 *)
Lemma bsim_9441_00 : halts (TM_from_str "1RB1LG_1LC0RF_1LD0LB_0LE0LG_1LF1LC_1RB0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42448598). vm_cast_no_check (eq_refl (Some true)). Qed.
