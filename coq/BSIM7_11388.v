(* BSIM7_11388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97770558129 ops=47202049 p=5 *)
Lemma bsim_11388_00 : halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_1RE1LG_0LF1LE_1LB1RA_---1LF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 47202065). vm_cast_no_check (eq_refl (Some true)). Qed.
