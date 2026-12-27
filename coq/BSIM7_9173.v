(* BSIM7_9173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82512363354965 ops=33474306 p=7 *)
Lemma bsim_9173_00 : halts (TM_from_str "1RB0RD_1RC0LE_0RD0RG_1LE1RB_1LF1RF_0LB1LB_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33474322). vm_cast_no_check (eq_refl (Some true)). Qed.
