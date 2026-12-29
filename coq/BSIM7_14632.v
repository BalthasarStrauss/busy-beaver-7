(* BSIM7_14632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18015486153090 ops=25532594 p=12 *)
Lemma bsim_14632_00 : halts (TM_from_str "1RB0RB_1LC0RA_1LD0LB_0LE1LG_1RE1RF_1LD1RB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25532610). vm_cast_no_check (eq_refl (Some true)). Qed.
