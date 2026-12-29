(* BSIM7_15045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50835924605 ops=22551945 p=11 *)
Lemma bsim_15045_00 : halts (TM_from_str "1RB0RC_1RC1LD_1RD1RA_1LE0LF_0LB0RB_0RG1LF_---1LB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22551961). vm_cast_no_check (eq_refl (Some true)). Qed.
