(* BSIM7_15649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21059073822706 ops=27008099 p=12 *)
Lemma bsim_15649_00 : halts (TM_from_str "1RB0LF_1RC1RG_0RD1RD_1RE0RA_1LA1LC_0LA1LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27008115). vm_cast_no_check (eq_refl (Some true)). Qed.
