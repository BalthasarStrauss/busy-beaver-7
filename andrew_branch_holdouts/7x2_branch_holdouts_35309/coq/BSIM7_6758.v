(* BSIM7_6758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=101736031497 ops=197358058 p=4 *)
Lemma bsim_6758_00 : ~ halts (TM_from_str "1RB1LD_1RC1RE_1LA1LE_1LA0LA_1LF0RB_---0LG_0LE0LC") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 197358074). vm_cast_no_check (eq_refl (Some false)). Qed.
