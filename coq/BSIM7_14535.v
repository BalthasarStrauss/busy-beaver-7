(* BSIM7_14535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65772245462800 ops=24903943 p=12 *)
Lemma bsim_14535_00 : halts (TM_from_str "1RB1RE_1RC0RB_0RD1RA_1RE0RG_1LF1RB_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24903959). vm_cast_no_check (eq_refl (Some true)). Qed.
