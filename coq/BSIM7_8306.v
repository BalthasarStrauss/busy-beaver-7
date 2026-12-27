(* BSIM7_8306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93783203166 ops=39056510 p=10 *)
Lemma bsim_8306_00 : halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1LB_1LB0RC_1LG---_0LA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39056526). vm_cast_no_check (eq_refl (Some true)). Qed.
