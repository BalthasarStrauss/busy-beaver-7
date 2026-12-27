(* BSIM7_11308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148522649037823 ops=46821721 p=8 *)
Lemma bsim_11308_00 : halts (TM_from_str "1RB1RD_1LB1RC_0LF0RD_1LE0RF_0LC---_1RA0RG_1LE0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
