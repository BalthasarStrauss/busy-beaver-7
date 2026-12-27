(* BSIM7_5882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2408044606894 ops=36845128 p=6 *)
Lemma bsim_5882_00 : halts (TM_from_str "1RB0LG_1RC0RG_1RD0LF_0RE1RA_1LF---_1LC1LF_1LC0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36845144). vm_cast_no_check (eq_refl (Some true)). Qed.
