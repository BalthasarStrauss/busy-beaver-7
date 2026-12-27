(* BSIM7_8092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66719999450987 ops=35231370 p=12 *)
Lemma bsim_8092_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD1LF_1LA1RE_1LA1LE_0LG1RB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231386). vm_cast_no_check (eq_refl (Some true)). Qed.
