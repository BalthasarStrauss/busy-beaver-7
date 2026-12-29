(* BSIM7_2115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1865481741 ops=8653486 p=12 *)
Lemma bsim_2115_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_0LG---_1RB1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8653502). vm_cast_no_check (eq_refl (Some false)). Qed.
