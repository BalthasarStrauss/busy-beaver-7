(* BSIM7_6914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11058855338154 ops=35429289 p=6 *)
Lemma bsim_6914_00 : halts (TM_from_str "1RB0LB_0RC1LA_1LD1RE_0LA0RC_0RD0RF_0LE1RG_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35429305). vm_cast_no_check (eq_refl (Some true)). Qed.
