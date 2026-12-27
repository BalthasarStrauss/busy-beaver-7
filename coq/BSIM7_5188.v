(* BSIM7_5188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143831907978386 ops=32953050 p=12 *)
Lemma bsim_5188_00 : halts (TM_from_str "1RB0LA_0LB0LC_1RD1RG_1RE1RC_0RF0RD_1LB1RD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32953066). vm_cast_no_check (eq_refl (Some true)). Qed.
