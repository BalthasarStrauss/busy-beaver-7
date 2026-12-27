(* BSIM7_9352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154474954600086 ops=41987784 p=12 *)
Lemma bsim_9352_00 : halts (TM_from_str "1RB1RF_1RC1LB_1RD1LE_0LB0RE_1LF0LB_1RG0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41987800). vm_cast_no_check (eq_refl (Some true)). Qed.
