(* BSIM7_6391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33908984235574 ops=22385403 p=12 *)
Lemma bsim_6391_00 : halts (TM_from_str "1RB---_1RC1RF_0RD0RA_1LE0LF_1RD0RB_1LG1RE_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22385419). vm_cast_no_check (eq_refl (Some true)). Qed.
