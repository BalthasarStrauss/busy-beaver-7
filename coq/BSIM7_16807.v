(* BSIM7_16807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14444657425876 ops=22601507 p=12 *)
Lemma bsim_16807_00 : halts (TM_from_str "1RB1LC_0LA0LF_1LD---_1LE0LE_1LA0RB_1LD1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22601523). vm_cast_no_check (eq_refl (Some true)). Qed.
