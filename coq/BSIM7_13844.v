(* BSIM7_13844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10393381360008 ops=22543126 p=12 *)
Lemma bsim_13844_00 : halts (TM_from_str "1RB1LE_0RC1RB_0LD0RB_1LA---_0LB1RF_0LG1LF_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22543142). vm_cast_no_check (eq_refl (Some true)). Qed.
