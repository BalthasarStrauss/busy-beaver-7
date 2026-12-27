(* BSIM7_5708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162558453660 ops=36300285 p=12 *)
Lemma bsim_5708_00 : halts (TM_from_str "1RB1LA_1RC0RD_1LD1LF_1LE1LE_1RG0LA_1LC0RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36300301). vm_cast_no_check (eq_refl (Some true)). Qed.
