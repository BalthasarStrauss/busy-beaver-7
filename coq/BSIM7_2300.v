(* BSIM7_2300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200882625202 ops=32104853 p=12 *)
Lemma bsim_2300_00 : halts (TM_from_str "1RB1LA_0RC0RG_1LD1LA_1LE0LA_0RF0LD_---1RB_1RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32104869). vm_cast_no_check (eq_refl (Some true)). Qed.
