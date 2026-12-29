(* BSIM7_5142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=423893161176004 ops=80187303 p=7 *)
Lemma bsim_5142_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1RD_---0LE_1RC1LF_1LE0LB_1LA0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 80187319). vm_cast_no_check (eq_refl (Some true)). Qed.
