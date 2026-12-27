(* BSIM7_4963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29338872716234 ops=32347220 p=12 *)
Lemma bsim_4963_00 : halts (TM_from_str "1RB1RE_0RC1LA_1LD0RA_0LE1LC_1RG0LF_0LB0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32347236). vm_cast_no_check (eq_refl (Some true)). Qed.
