(* BSIM7_15203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53323381802450 ops=21019591 p=12 *)
Lemma bsim_15203_00 : halts (TM_from_str "1RB1RF_1RC0LB_0RD---_1LE1RD_1LB0RA_1RE0RG_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21019607). vm_cast_no_check (eq_refl (Some true)). Qed.
