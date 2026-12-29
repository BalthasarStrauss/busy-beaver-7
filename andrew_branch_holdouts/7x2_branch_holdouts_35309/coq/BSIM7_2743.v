(* BSIM7_2743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3730939897 ops=21991193 p=12 *)
Lemma bsim_2743_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LG---_0LA1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 21991209). vm_cast_no_check (eq_refl (Some false)). Qed.
