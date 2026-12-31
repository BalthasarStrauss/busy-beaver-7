(* BSIM7_18320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34458360336723 ops=22733200 p=12 *)
Lemma bsim_18320_00 : halts (TM_from_str "1RB0RA_1LC0LB_1LD1LB_1RE1RD_1RA1RF_---0RG_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22733216). vm_cast_no_check (eq_refl (Some true)). Qed.
