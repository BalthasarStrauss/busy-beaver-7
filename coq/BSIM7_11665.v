(* BSIM7_11665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109764914665 ops=47538512 p=6 *)
Lemma bsim_11665_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0LF_0RE0LD_0LC1RF_0RB1RA_1RB1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47538528). vm_cast_no_check (eq_refl (Some true)). Qed.
