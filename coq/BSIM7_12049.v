(* BSIM7_12049.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12049) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5814193803959 ops=34671333 p=12 *)
Lemma bsim_12049_00 : halts (TM_from_str "1RB0RG_0RC1LE_1LB1RD_0LE0RA_1RD1LF_1LG---_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34671349). vm_cast_no_check (eq_refl (Some true)). Qed.
