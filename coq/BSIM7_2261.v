(* BSIM7_2261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199251538714 ops=31611246 p=12 *)
Lemma bsim_2261_00 : halts (TM_from_str "1RB0LE_1RC1RB_0RD0RG_1RE0RB_1LA0LF_0LD0LD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31611262). vm_cast_no_check (eq_refl (Some true)). Qed.
