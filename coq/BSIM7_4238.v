(* BSIM7_4238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91331461530 ops=30885655 p=12 *)
Lemma bsim_4238_00 : halts (TM_from_str "1RB1LF_0RC1RB_1RD1RF_0LE0LG_0RB1LD_1LA0LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30885671). vm_cast_no_check (eq_refl (Some true)). Qed.
