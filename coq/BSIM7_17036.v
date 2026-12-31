(* BSIM7_17036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8936632328830 ops=23570710 p=12 *)
Lemma bsim_17036_00 : halts (TM_from_str "1RB0LD_1RC0RB_0LA0RB_1RG0LE_1LF0RE_1LC---_1LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
