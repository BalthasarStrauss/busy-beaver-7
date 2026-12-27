(* BSIM7_2082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81386701223 ops=29825407 p=12 *)
Lemma bsim_2082_00 : halts (TM_from_str "1RB1LD_1LC0RD_1LE0RA_1LB0LE_1RF0LB_0RB1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825423). vm_cast_no_check (eq_refl (Some true)). Qed.
