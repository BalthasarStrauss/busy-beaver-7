(* BSIM7_10159.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10159) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1781210872299697 ops=34643473 p=11 *)
Lemma bsim_10159_00 : halts (TM_from_str "1RB1LA_1LC0RG_1RD1RC_1LE1RA_1LF0LE_1LB1RA_---0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 34643489). vm_cast_no_check (eq_refl (Some true)). Qed.
