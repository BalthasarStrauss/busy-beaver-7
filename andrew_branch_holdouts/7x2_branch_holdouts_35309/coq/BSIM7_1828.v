(* BSIM7_1828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1477440681714 ops=6037212 p=12 *)
Lemma bsim_1828_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1RC_1LF1LG_0LB1LF_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6037228). vm_cast_no_check (eq_refl (Some true)). Qed.
