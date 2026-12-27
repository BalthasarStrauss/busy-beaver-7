(* BSIM7_2191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27304651057016 ops=30870781 p=7 *)
Lemma bsim_2191_00 : halts (TM_from_str "1RB0RC_1RC1RB_1LD0LC_1RE1LC_0RF1RE_0RA1RG_---1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30870797). vm_cast_no_check (eq_refl (Some true)). Qed.
