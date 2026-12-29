(* BSIM7_13049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35342545037747 ops=31955215 p=6 *)
Lemma bsim_13049_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0LF_0RB---_1RD0RA_1RF0RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31955231). vm_cast_no_check (eq_refl (Some true)). Qed.
