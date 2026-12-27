(* BSIM7_4151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12508491520437 ops=20903199 p=12 *)
Lemma bsim_4151_00 : halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RE1RF_---1RF_0RA0RG_1LG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20903215). vm_cast_no_check (eq_refl (Some true)). Qed.
