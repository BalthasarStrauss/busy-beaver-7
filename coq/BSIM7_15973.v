(* BSIM7_15973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60317727903531 ops=21672105 p=12 *)
Lemma bsim_15973_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LG1LA_1RE1RE_1LA0RE_1LB0RB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21672121). vm_cast_no_check (eq_refl (Some true)). Qed.
