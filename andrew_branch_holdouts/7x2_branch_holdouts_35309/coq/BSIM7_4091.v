(* BSIM7_4091.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4091) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302639219009 ops=43472278 p=12 *)
Lemma bsim_4091_00 : halts (TM_from_str "1RB1LB_1LC1RE_0RD0LC_0LB1LA_0RF0RG_1RB0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472294). vm_cast_no_check (eq_refl (Some true)). Qed.
