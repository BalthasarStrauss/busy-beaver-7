(* BSIM7_1908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24412048214 ops=27587358 p=10 *)
Lemma bsim_1908_00 : halts (TM_from_str "1RB---_1RC0LB_0LD0RE_0LF1LC_0LA0RB_1RF1LG_1LA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27587374). vm_cast_no_check (eq_refl (Some true)). Qed.
