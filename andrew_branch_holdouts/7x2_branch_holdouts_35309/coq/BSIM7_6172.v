(* BSIM7_6172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=306780254244 ops=94899958 p=6 *)
Lemma bsim_6172_00 : halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1RE1LC_0LF0RE_0RD1LG_0LC1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 94899974). vm_cast_no_check (eq_refl (Some true)). Qed.
