(* BSIM7_16170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48480206337 ops=20639460 p=12 *)
Lemma bsim_16170_00 : halts (TM_from_str "1RB---_1RC1RG_1RD1LG_0RE1RE_0LF0RD_1LB1LA_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20639476). vm_cast_no_check (eq_refl (Some true)). Qed.
