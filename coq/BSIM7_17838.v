(* BSIM7_17838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41162533687909 ops=24911411 p=12 *)
Lemma bsim_17838_00 : halts (TM_from_str "1RB1LB_1LC1RB_1RD0LC_0RE0LB_1LE1RF_1RG0RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24911427). vm_cast_no_check (eq_refl (Some true)). Qed.
