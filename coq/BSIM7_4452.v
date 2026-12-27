(* BSIM7_4452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1649839109097 ops=27570464 p=8 *)
Lemma bsim_4452_00 : halts (TM_from_str "1RB1RG_0LC---_1LE0RD_1RC0LB_1RF1LC_0RC1RA_1RF0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27570480). vm_cast_no_check (eq_refl (Some true)). Qed.
