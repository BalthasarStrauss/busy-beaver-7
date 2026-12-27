(* BSIM7_10703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=298593344704507 ops=44845885 p=7 *)
Lemma bsim_10703_00 : halts (TM_from_str "1RB0LE_1LC---_0LE0RD_1RC1LD_1LG0RF_1RE0RA_0LA0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44845901). vm_cast_no_check (eq_refl (Some true)). Qed.
