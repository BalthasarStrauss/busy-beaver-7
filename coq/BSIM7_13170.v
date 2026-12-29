(* BSIM7_13170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145410904590069 ops=27606292 p=9 *)
Lemma bsim_13170_00 : halts (TM_from_str "1RB1LC_0RC1RE_0RD0RA_0RE0LF_1RF---_1LG0RB_0LA1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27606308). vm_cast_no_check (eq_refl (Some true)). Qed.
