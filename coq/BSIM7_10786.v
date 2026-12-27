(* BSIM7_10786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134692125943052 ops=45274358 p=12 *)
Lemma bsim_10786_00 : halts (TM_from_str "1RB---_1RC1LD_0LD0LB_0LG0RE_1RF1RE_1RD0RG_1LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45274374). vm_cast_no_check (eq_refl (Some true)). Qed.
