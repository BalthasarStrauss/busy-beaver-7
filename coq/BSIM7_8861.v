(* BSIM7_8861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75602888413588 ops=40828756 p=8 *)
Lemma bsim_8861_00 : halts (TM_from_str "1RB1LG_1LC1RE_1RF0LD_1LA1RB_0RB1RE_---1RA_0LF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40828772). vm_cast_no_check (eq_refl (Some true)). Qed.
