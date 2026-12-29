(* BSIM7_14764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36334929644894 ops=22049390 p=10 *)
Lemma bsim_14764_00 : halts (TM_from_str "1RB0RA_0LC1RA_0RA1LD_1LE0LF_1LB1LG_0LC1LF_---1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22049406). vm_cast_no_check (eq_refl (Some true)). Qed.
