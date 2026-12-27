(* BSIM7_5321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54269617595920 ops=34235457 p=12 *)
Lemma bsim_5321_00 : halts (TM_from_str "1RB1LC_1RC0RD_1LA0LB_1RF1RE_1RA1RE_---1RG_1RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34235473). vm_cast_no_check (eq_refl (Some true)). Qed.
