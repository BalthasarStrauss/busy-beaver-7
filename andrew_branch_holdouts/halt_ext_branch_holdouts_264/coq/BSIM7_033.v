(* BSIM7_033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 33) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11858067041 ops=30756628 p=12 *)
Lemma bsim_033_00 : halts (TM_from_str "1RB1LA_1LC1RC_0LD1RD_0RE0RB_1LF1RG_0LA---_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30756644). vm_cast_no_check (eq_refl (Some true)). Qed.
