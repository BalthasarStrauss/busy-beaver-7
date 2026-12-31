(* BSIM7_17142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61576598375315 ops=23251755 p=12 *)
Lemma bsim_17142_00 : halts (TM_from_str "1RB1LA_1RC1RF_1RD0LG_0RE0RD_1LF---_1LG0RB_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23251771). vm_cast_no_check (eq_refl (Some true)). Qed.
