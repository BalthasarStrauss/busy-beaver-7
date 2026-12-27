(* BSIM7_9372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95747204267 ops=42105276 p=6 *)
Lemma bsim_9372_00 : halts (TM_from_str "1RB---_0LC0RA_1LG1LD_1RE1RD_1RF0RE_1RC0LB_0RB0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42105292). vm_cast_no_check (eq_refl (Some true)). Qed.
