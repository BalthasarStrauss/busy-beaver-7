(* BSIM7_18460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49860870147793 ops=23349262 p=12 *)
Lemma bsim_18460_00 : halts (TM_from_str "1RB0RE_0RC0LD_0RD1LG_1LE1RC_1LA1LF_0LG---_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23349278). vm_cast_no_check (eq_refl (Some true)). Qed.
