(* BSIM7_3918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179641116463494 ops=22525588 p=12 *)
Lemma bsim_3918_00 : halts (TM_from_str "1RB0LC_0RC1RC_1LD1LF_1LE0LB_0LG1LA_---0RB_0RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525604). vm_cast_no_check (eq_refl (Some true)). Qed.
