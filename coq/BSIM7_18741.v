(* BSIM7_18741.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18741) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16020829012287 ops=24601484 p=12 *)
Lemma bsim_18741_00 : halts (TM_from_str "1RB0RA_0RC1RF_1RD0LD_1LE0LD_1RA0LD_0RG---_1LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24601500). vm_cast_no_check (eq_refl (Some true)). Qed.
