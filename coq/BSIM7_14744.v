(* BSIM7_14744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36656527806377 ops=25903825 p=12 *)
Lemma bsim_14744_00 : halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0RE0LD_1LD1LB_1RG1LC_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25903841). vm_cast_no_check (eq_refl (Some true)). Qed.
