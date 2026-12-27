(* BSIM7_8093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77610119100055 ops=35256516 p=10 *)
Lemma bsim_8093_00 : halts (TM_from_str "1RB0RA_1LC1RE_0RD0LC_0LB1LA_0RF1RG_1RA0LG_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35256532). vm_cast_no_check (eq_refl (Some true)). Qed.
