(* BSIM7_15099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188648982 ops=26166502 p=12 *)
Lemma bsim_15099_00 : halts (TM_from_str "1RB1RC_1LB1LA_1LD1RC_---1LE_0LA0RF_0LG1RE_1LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166518). vm_cast_no_check (eq_refl (Some true)). Qed.
