(* BSIM7_8355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737555465747 ops=39213402 p=12 *)
Lemma bsim_8355_00 : halts (TM_from_str "1RB---_1LB0LC_0LD0LC_1RE1LD_1RD0RF_1RA0RG_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39213418). vm_cast_no_check (eq_refl (Some true)). Qed.
