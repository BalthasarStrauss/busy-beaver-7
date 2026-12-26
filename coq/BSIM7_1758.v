(* BSIM7_1758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32990876879523 ops=25903825 p=12 *)
Lemma bsim_1758_00 : halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0RE0LD_1LB1LB_1RG1LC_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25903841). vm_cast_no_check (eq_refl (Some true)). Qed.
