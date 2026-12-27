(* BSIM7_3638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201565515791935 ops=39960700 p=12 *)
Lemma bsim_3638_00 : halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_---1RE_1LF0RE_1RG0LA_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39960716). vm_cast_no_check (eq_refl (Some true)). Qed.
