(* BSIM7_13368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185598883242 ops=27751541 p=9 *)
Lemma bsim_13368_00 : halts (TM_from_str "1RB1LF_0LB1LC_0LD1RC_1LA0RE_1RD0RE_0LG---_0LC1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27751557). vm_cast_no_check (eq_refl (Some true)). Qed.
