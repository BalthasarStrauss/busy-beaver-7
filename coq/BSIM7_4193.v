(* BSIM7_4193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31864571263447 ops=25279104 p=12 *)
Lemma bsim_4193_00 : halts (TM_from_str "1RB0RF_0LC0RG_1RG0LD_1RE---_1LF1LE_0LB0LE_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25279120). vm_cast_no_check (eq_refl (Some true)). Qed.
