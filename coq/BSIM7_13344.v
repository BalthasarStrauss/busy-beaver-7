(* BSIM7_13344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36388059733834 ops=24734248 p=12 *)
Lemma bsim_13344_00 : halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_0RA---_1RF0RF_0RG0LA_1RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24734264). vm_cast_no_check (eq_refl (Some true)). Qed.
