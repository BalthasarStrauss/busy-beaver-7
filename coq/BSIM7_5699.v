(* BSIM7_5699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368878400943 ops=36184530 p=10 *)
Lemma bsim_5699_00 : halts (TM_from_str "1RB0LG_1LC0RF_---1LD_0LE1LA_1RF1LD_1RB0RE_0LB1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36184546). vm_cast_no_check (eq_refl (Some true)). Qed.
