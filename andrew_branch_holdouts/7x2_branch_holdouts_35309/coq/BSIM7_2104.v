(* BSIM7_2104.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2104) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1858141387 ops=8619433 p=12 *)
Lemma bsim_2104_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_0LG---_0RB1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8619449). vm_cast_no_check (eq_refl (Some false)). Qed.
