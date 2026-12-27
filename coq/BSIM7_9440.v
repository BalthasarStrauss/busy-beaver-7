(* BSIM7_9440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121016514439306 ops=42448582 p=12 *)
Lemma bsim_9440_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE0LG_1LA1LC_1RB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42448598). vm_cast_no_check (eq_refl (Some true)). Qed.
