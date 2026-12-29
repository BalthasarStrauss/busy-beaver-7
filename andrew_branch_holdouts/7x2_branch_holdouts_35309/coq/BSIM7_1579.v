(* BSIM7_1579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118657514389 ops=3173044 p=12 *)
Lemma bsim_1579_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RC_0LC0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3173060). vm_cast_no_check (eq_refl (Some true)). Qed.
