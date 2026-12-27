(* BSIM7_7621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133905049409 ops=26092414 p=10 *)
Lemma bsim_7621_00 : halts (TM_from_str "1RB1RA_1RC1RF_0LD0RB_1LG0RE_1LF---_0LC1RD_1LA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26092430). vm_cast_no_check (eq_refl (Some true)). Qed.
