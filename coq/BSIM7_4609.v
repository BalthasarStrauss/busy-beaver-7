(* BSIM7_4609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=200882602854 ops=32104853 p=12 *)
Lemma bsim_4609_00 : halts (TM_from_str "1RB1LA_1RC0RD_1LD0RD_1RE1LE_0RG0LF_1LE0LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32104869). vm_cast_no_check (eq_refl (Some true)). Qed.
