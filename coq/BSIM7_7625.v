(* BSIM7_7625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68714113385156 ops=26220751 p=12 *)
Lemma bsim_7625_00 : halts (TM_from_str "1RB0LF_1RC1RA_0RD1LD_1RE0RB_1RF0RG_1LA0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26220767). vm_cast_no_check (eq_refl (Some true)). Qed.
