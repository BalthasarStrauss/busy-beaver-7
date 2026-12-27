(* BSIM7_2740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98017822753 ops=29345779 p=10 *)
Lemma bsim_2740_00 : halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_1RC1RE_1RC1RG_1RA0LG_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29345795). vm_cast_no_check (eq_refl (Some true)). Qed.
