(* BSIM7_10291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=406544189449984 ops=43917872 p=12 *)
Lemma bsim_10291_00 : halts (TM_from_str "1RB1RC_1LC0LG_0LD0LB_1RE0RF_1RA0LC_1RG---_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43917888). vm_cast_no_check (eq_refl (Some true)). Qed.
