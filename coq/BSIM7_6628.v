(* BSIM7_6628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28158509069977 ops=37143646 p=12 *)
Lemma bsim_6628_00 : halts (TM_from_str "1RB1LB_1LC0RE_1LG1LD_1LE1LF_1RB1RE_1RF0LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37143662). vm_cast_no_check (eq_refl (Some true)). Qed.
