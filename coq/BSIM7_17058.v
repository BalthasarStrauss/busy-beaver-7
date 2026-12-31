(* BSIM7_17058.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17058) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10878261405760 ops=20909965 p=8 *)
Lemma bsim_17058_00 : halts (TM_from_str "1RB0LG_1LC1LD_0LF1RD_0RC0LE_---0RF_1LG0RB_1RC1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20909981). vm_cast_no_check (eq_refl (Some true)). Qed.
