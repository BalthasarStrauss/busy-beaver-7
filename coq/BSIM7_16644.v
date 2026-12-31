(* BSIM7_16644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64877038007 ops=22593545 p=10 *)
Lemma bsim_16644_00 : halts (TM_from_str "1RB1LE_0RC0RG_1RD0RG_1LA0LG_0LF---_0LG1LF_1RB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22593561). vm_cast_no_check (eq_refl (Some true)). Qed.
