(* BSIM7_1054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233866145286 ops=90032001 p=12 *)
Lemma bsim_1054_00 : halts (TM_from_str "1RB1LC_1RC0RB_0LD0RC_1LA1LE_1LG0LF_1LD---_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90032017). vm_cast_no_check (eq_refl (Some true)). Qed.
