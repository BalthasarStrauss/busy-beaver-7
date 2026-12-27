(* BSIM7_2877.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53836645897209 ops=35924533 p=6 *)
Lemma bsim_2877_00 : halts (TM_from_str "1RB1LG_1LC0LF_1LD0LB_1RE0LA_1LA0RE_0RE0RD_0LC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35924549). vm_cast_no_check (eq_refl (Some true)). Qed.
