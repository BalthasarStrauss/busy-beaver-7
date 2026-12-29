(* BSIM7_7036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26165904861 ops=249935121 p=12 *)
Lemma bsim_7036_00 : halts (TM_from_str "1RB0RF_1LC0LE_1RD0LD_1LB0LB_1RE0RA_1RG0RE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 249935137). vm_cast_no_check (eq_refl (Some true)). Qed.
