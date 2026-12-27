(* BSIM7_3260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730961568403 ops=32743847 p=12 *)
Lemma bsim_3260_00 : halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1LA1LE_0RG0RA_1RE1RF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.
