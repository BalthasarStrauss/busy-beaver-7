(* BSIM7_8690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84828348009 ops=40360561 p=12 *)
Lemma bsim_8690_00 : halts (TM_from_str "1RB1LC_1LC1RE_---1RD_1LG0RE_1LF1RB_0LD0LG_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.
