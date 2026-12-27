(* BSIM7_5764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77306687221934 ops=25481809 p=9 *)
Lemma bsim_5764_00 : halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LA0LA_1RF1RA_0RC0RB_1LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25481825). vm_cast_no_check (eq_refl (Some true)). Qed.
