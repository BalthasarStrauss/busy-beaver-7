(* BSIM7_4793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10137637613 ops=63821822 p=6 *)
Lemma bsim_4793_00 : halts (TM_from_str "1RB1LD_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 63821838). vm_cast_no_check (eq_refl (Some true)). Qed.
