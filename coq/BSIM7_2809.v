(* BSIM7_2809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43504872806025 ops=35223115 p=8 *)
Lemma bsim_2809_00 : halts (TM_from_str "1RB---_1RC0LE_1LD0RA_0LG0LC_0RB0RF_1RE0RA_1RF1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35223131). vm_cast_no_check (eq_refl (Some true)). Qed.
