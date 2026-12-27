(* BSIM7_9207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127175586411 ops=40025925 p=12 *)
Lemma bsim_9207_00 : halts (TM_from_str "1RB1LE_1RC0LA_1LD0RD_1LC0RE_1RF1LA_---0RG_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40025941). vm_cast_no_check (eq_refl (Some true)). Qed.
