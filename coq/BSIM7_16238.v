(* BSIM7_16238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23236219204334 ops=21048555 p=12 *)
Lemma bsim_16238_00 : halts (TM_from_str "1RB0LG_0LC0RE_1RE1LD_1LB0LF_1RB0RE_1LA0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21048571). vm_cast_no_check (eq_refl (Some true)). Qed.
