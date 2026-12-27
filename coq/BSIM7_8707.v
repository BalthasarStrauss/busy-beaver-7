(* BSIM7_8707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216466768533363 ops=40436420 p=12 *)
Lemma bsim_8707_00 : halts (TM_from_str "1RB0RD_1RC1LD_1LB1RF_0RE0LB_---0LF_1RB1RG_0LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40436436). vm_cast_no_check (eq_refl (Some true)). Qed.
