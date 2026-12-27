(* BSIM7_10911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166800125388065 ops=45981575 p=12 *)
Lemma bsim_10911_00 : halts (TM_from_str "1RB0RA_1RC1LC_0LD1RA_0RB1LE_1LD0LF_1LG---_0LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45981591). vm_cast_no_check (eq_refl (Some true)). Qed.
