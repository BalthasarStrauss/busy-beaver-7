(* BSIM7_10356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=377367352954 ops=44121448 p=8 *)
Lemma bsim_10356_00 : halts (TM_from_str "1RB0RB_1LC0LB_0RE0LD_1LB1RF_1RD1RA_0RG---_1RC1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44121464). vm_cast_no_check (eq_refl (Some true)). Qed.
