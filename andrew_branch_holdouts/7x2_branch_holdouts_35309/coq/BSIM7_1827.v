(* BSIM7_1827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1477443244194 ops=6037212 p=12 *)
Lemma bsim_1827_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1RC_1LF1LG_0LB0RB_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6037228). vm_cast_no_check (eq_refl (Some true)). Qed.
