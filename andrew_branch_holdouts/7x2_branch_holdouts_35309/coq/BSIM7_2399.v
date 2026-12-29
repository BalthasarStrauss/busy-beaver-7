(* BSIM7_2399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13830193996 ops=15841637 p=12 *)
Lemma bsim_2399_00 : halts (TM_from_str "1RB1RA_1LC1LE_1LF0LD_1LA0LG_1RF1LE_---0RA_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 15841653). vm_cast_no_check (eq_refl (Some true)). Qed.
