(* BSIM7_2708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51689523611 ops=25356193 p=12 *)
Lemma bsim_2708_00 : halts (TM_from_str "1RB1LC_0RC0LA_1RD1RE_1LB1LE_1LF0RG_---1LD_1RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25356209). vm_cast_no_check (eq_refl (Some true)). Qed.
