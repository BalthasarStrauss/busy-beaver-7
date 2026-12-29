(* BSIM7_14730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63926509119402 ops=25822016 p=12 *)
Lemma bsim_14730_00 : halts (TM_from_str "1RB1RB_1LC0RG_1LD1RC_1RF0LE_1LD1LC_---0RA_0RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25822032). vm_cast_no_check (eq_refl (Some true)). Qed.
