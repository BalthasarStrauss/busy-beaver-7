(* BSIM7_2133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22254934813 ops=8902981 p=4 *)
Lemma bsim_2133_00 : halts (TM_from_str "1RB---_1RC1RG_1RD0RD_1RE0LF_1LD0RB_0RA0LD_0RE0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 8902997). vm_cast_no_check (eq_refl (Some true)). Qed.
