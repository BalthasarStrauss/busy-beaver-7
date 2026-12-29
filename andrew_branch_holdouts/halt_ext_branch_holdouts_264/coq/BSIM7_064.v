(* BSIM7_064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 64) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10702949009 ops=453330149 p=12 *)
Lemma bsim_064_00 : halts (TM_from_str "1RB0RB_1LC0RE_1LD1LB_1LA1LF_---1RA_0LG1LG_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 453330165). vm_cast_no_check (eq_refl (Some true)). Qed.
