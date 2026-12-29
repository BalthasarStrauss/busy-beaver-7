(* BSIM7_13052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8626855422305 ops=32295413 p=5 *)
Lemma bsim_13052_00 : halts (TM_from_str "1RB1RF_1RC0LE_1RD0RA_1LB1LD_0LD0LE_0RG1RF_1RB---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 32295429). vm_cast_no_check (eq_refl (Some true)). Qed.
