(* BSIM7_7153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27811402224110 ops=28025256 p=12 *)
Lemma bsim_7153_00 : halts (TM_from_str "1RB---_0RC1RG_1LD1RA_0LE0RF_1RA1LF_0LE0LF_0RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28025272). vm_cast_no_check (eq_refl (Some true)). Qed.
