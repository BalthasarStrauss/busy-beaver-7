(* BSIM7_10140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160751192454 ops=32104853 p=12 *)
Lemma bsim_10140_00 : halts (TM_from_str "1RB1LA_0RC0RG_1LD1LA_1LE0LA_1RF0LD_---1LB_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32104869). vm_cast_no_check (eq_refl (Some true)). Qed.
