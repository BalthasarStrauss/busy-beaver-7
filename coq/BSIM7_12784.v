(* BSIM7_12784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3326523682011 ops=21864289 p=7 *)
Lemma bsim_12784_00 : halts (TM_from_str "1RB1LE_1RC1LF_1RD0LA_1RE0RC_1RF1LG_1LA1RE_---0LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21864305). vm_cast_no_check (eq_refl (Some true)). Qed.
