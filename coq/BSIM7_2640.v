(* BSIM7_2640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16415794885999 ops=34049501 p=10 *)
Lemma bsim_2640_00 : halts (TM_from_str "1RB0LD_1RC0RA_0RD0RB_1LE1LF_1LB0LE_0LG0RD_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34049517). vm_cast_no_check (eq_refl (Some true)). Qed.
