(* BSIM7_6193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152324226588520 ops=35892944 p=10 *)
Lemma bsim_6193_00 : halts (TM_from_str "1RB1LC_1RC1RE_1LD1LA_1LF0LC_0RF0RD_0RG0RD_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35892960). vm_cast_no_check (eq_refl (Some true)). Qed.
