(* BSIM7_12554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150291372057919 ops=36456545 p=7 *)
Lemma bsim_12554_00 : halts (TM_from_str "1RB0LE_0LB0RC_1RD1RB_1RE1RG_1LF0LA_0RF1LA_---0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36456561). vm_cast_no_check (eq_refl (Some true)). Qed.
