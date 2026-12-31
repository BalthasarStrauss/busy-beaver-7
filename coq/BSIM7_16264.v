(* BSIM7_16264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20048929174786 ops=21088768 p=9 *)
Lemma bsim_16264_00 : halts (TM_from_str "1RB1RF_0RC0RA_1RD0RG_1LE0LD_0RA1LD_1RE1RA_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21088784). vm_cast_no_check (eq_refl (Some true)). Qed.
