(* BSIM7_9661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139587438461 ops=30421669 p=10 *)
Lemma bsim_9661_00 : halts (TM_from_str "1RB---_1RC0RA_1LD0RF_0LE0LD_0RF0LG_1RG0RB_0RB0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30421685). vm_cast_no_check (eq_refl (Some true)). Qed.
