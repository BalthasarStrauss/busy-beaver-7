(* BSIM7_5226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19758283354003 ops=24554870 p=12 *)
Lemma bsim_5226_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_0RB1RE_0RB0RE_0LA1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24554886). vm_cast_no_check (eq_refl (Some true)). Qed.
