(* BSIM7_16879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23829218088243 ops=23238364 p=12 *)
Lemma bsim_16879_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RE_1LE---_1RF0RA_0RG0LG_1LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23238380). vm_cast_no_check (eq_refl (Some true)). Qed.
