(* BSIM7_14170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301557134107 ops=24246707 p=12 *)
Lemma bsim_14170_00 : halts (TM_from_str "1RB---_1LC1RF_1LF0RD_1RC0RE_1RC0LA_0LG0RG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
