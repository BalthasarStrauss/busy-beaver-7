(* BSIM7_14285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301549491069 ops=24826835 p=12 *)
Lemma bsim_14285_00 : halts (TM_from_str "1RB0RA_1RC0LF_0RD0LA_1RE0RA_1LB0RG_1LB0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
