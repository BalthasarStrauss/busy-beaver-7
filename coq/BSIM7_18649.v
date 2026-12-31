(* BSIM7_18649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58669964481548 ops=24189496 p=12 *)
Lemma bsim_18649_00 : halts (TM_from_str "1RB0RG_1RC0LD_1RD0RF_1LE0LB_1RC1LB_0RA1RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24189512). vm_cast_no_check (eq_refl (Some true)). Qed.
