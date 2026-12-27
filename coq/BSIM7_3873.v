(* BSIM7_3873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70578823593 ops=33022845 p=6 *)
Lemma bsim_3873_00 : halts (TM_from_str "1RB1RG_1LC0RD_1LA0RC_1LE0LA_0LF0LB_1RD1LD_---0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33022861). vm_cast_no_check (eq_refl (Some true)). Qed.
