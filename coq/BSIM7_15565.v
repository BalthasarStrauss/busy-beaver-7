(* BSIM7_15565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25092460727498 ops=23235456 p=10 *)
Lemma bsim_15565_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB1LE_0LF1LG_1LC1RF_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23235472). vm_cast_no_check (eq_refl (Some true)). Qed.
