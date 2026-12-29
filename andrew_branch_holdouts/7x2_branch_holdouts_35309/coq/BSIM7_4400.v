(* BSIM7_4400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120102554521 ops=51203115 p=6 *)
Lemma bsim_4400_00 : halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LB1RE_0RF1RA_1RB0RG_1RF0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 51203131). vm_cast_no_check (eq_refl (Some true)). Qed.
