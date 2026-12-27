(* BSIM7_7894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36730148301995 ops=33378356 p=12 *)
Lemma bsim_7894_00 : halts (TM_from_str "1RB1RC_1RC0LF_0RD1RG_0RE0RA_1LA---_1LB1LF_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33378372). vm_cast_no_check (eq_refl (Some true)). Qed.
