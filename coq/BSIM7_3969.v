(* BSIM7_3969.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3969) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57943497728136 ops=29366213 p=12 *)
Lemma bsim_3969_00 : halts (TM_from_str "1RB0LG_1LC0LF_0LD1LC_1RE0LA_0RB0RE_0RD0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29366229). vm_cast_no_check (eq_refl (Some true)). Qed.
