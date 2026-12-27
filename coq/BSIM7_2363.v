(* BSIM7_2363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5690524806809 ops=32842203 p=10 *)
Lemma bsim_2363_00 : halts (TM_from_str "1RB0LC_1RC1RD_1RD1LD_1LE0RB_---0LF_0LA0LG_0RA1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32842219). vm_cast_no_check (eq_refl (Some true)). Qed.
