(* BSIM7_11142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50171141997 ops=39583709 p=12 *)
Lemma bsim_11142_00 : halts (TM_from_str "1RB0RE_0LC1RF_1LD1LC_1RE1LC_---0RF_0RA0RG_1LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39583725). vm_cast_no_check (eq_refl (Some true)). Qed.
