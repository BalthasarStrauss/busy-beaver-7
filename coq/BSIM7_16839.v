(* BSIM7_16839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15948025046404 ops=23107587 p=7 *)
Lemma bsim_16839_00 : halts (TM_from_str "1RB1RC_1RC0LB_1RD0RF_1LE0RG_0RA1LF_---0LB_0RD1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23107603). vm_cast_no_check (eq_refl (Some true)). Qed.
