(* BSIM7_8423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81794023472914 ops=39693938 p=8 *)
Lemma bsim_8423_00 : halts (TM_from_str "1RB0RD_1LC1RE_0LD1LC_1LA1LF_1RB0RB_1LG0LA_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39693954). vm_cast_no_check (eq_refl (Some true)). Qed.
