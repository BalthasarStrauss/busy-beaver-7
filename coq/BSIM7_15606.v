(* BSIM7_15606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6001434790776 ops=26788301 p=8 *)
Lemma bsim_15606_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LA0LB_1RB1LE_0LG---_1RC0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26788317). vm_cast_no_check (eq_refl (Some true)). Qed.
