(* BSIM7_15903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54826571472714 ops=27664081 p=12 *)
Lemma bsim_15903_00 : halts (TM_from_str "1RB1RG_1RC1LF_0RD0RG_1RE1LF_1LF0LF_1RA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27664097). vm_cast_no_check (eq_refl (Some true)). Qed.
