(* BSIM7_12220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93835639970 ops=38954336 p=10 *)
Lemma bsim_12220_00 : halts (TM_from_str "1RB0LC_1LC0RF_0RA0LD_0LE1RC_1RA0LA_1RG---_0RB1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38954352). vm_cast_no_check (eq_refl (Some true)). Qed.
