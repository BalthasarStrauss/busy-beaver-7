(* BSIM7_2114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1465735599 ops=8653486 p=12 *)
Lemma bsim_2114_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_0LG---_1LA1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8653502). vm_cast_no_check (eq_refl (Some false)). Qed.
