(* BSIM7_16504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64812833589 ops=22080611 p=12 *)
Lemma bsim_16504_00 : halts (TM_from_str "1RB0LC_1RC---_1LD0RG_0RG1LE_1LA0LF_1LG1LC_0LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22080627). vm_cast_no_check (eq_refl (Some true)). Qed.
