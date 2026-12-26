(* BSIM7_1644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36358617323 ops=22164746 p=12 *)
Lemma bsim_1644_00 : halts (TM_from_str "1RB---_1LC0RE_0RA1LD_0LC0LB_1RF0RF_1RG1RD_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22164762). vm_cast_no_check (eq_refl (Some true)). Qed.
