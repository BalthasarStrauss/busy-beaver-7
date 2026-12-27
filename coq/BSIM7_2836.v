(* BSIM7_2836.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43493988822089 ops=35651516 p=12 *)
Lemma bsim_2836_00 : halts (TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RA0RE_0RF---_1RG0LF_0RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35651532). vm_cast_no_check (eq_refl (Some true)). Qed.
