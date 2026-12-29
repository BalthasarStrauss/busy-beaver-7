(* BSIM7_13608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790530708386 ops=20745022 p=8 *)
Lemma bsim_13608_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RF_0LE1LD_1RA0LC_1RA1RG_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745038). vm_cast_no_check (eq_refl (Some true)). Qed.
