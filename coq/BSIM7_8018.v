(* BSIM7_8018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64573314942886 ops=24506573 p=12 *)
Lemma bsim_8018_00 : halts (TM_from_str "1RB0RF_1RC0LC_1LD1LC_1RE1LB_1RB1LA_---1RG_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24506589). vm_cast_no_check (eq_refl (Some true)). Qed.
