(* BSIM7_3470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26521189804 ops=20855750 p=8 *)
Lemma bsim_3470_00 : halts (TM_from_str "1RB0LA_0RC0LC_1RD1LC_1RE1RA_1RF0LB_0LC0RG_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20855766). vm_cast_no_check (eq_refl (Some true)). Qed.
