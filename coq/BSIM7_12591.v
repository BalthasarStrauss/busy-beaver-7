(* BSIM7_12591.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71414605959235 ops=40773566 p=12 *)
Lemma bsim_12591_00 : halts (TM_from_str "1RB1LC_0LA1LG_0RD0LF_1RA1RE_1RD0RE_---1LB_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40773582). vm_cast_no_check (eq_refl (Some true)). Qed.
