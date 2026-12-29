(* BSIM7_13002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34205976273 ops=26026507 p=6 *)
Lemma bsim_13002_00 : halts (TM_from_str "1RB1LF_1LC0RB_1RD0LC_1LE1RE_0LA1LB_1LE1LG_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26026523). vm_cast_no_check (eq_refl (Some true)). Qed.
