(* BSIM7_11941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33867588784 ops=21426983 p=12 *)
Lemma bsim_11941_00 : halts (TM_from_str "1RB---_1LC1RB_1LE0LD_1LA1LE_1RF0LF_0LG0RB_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21426999). vm_cast_no_check (eq_refl (Some true)). Qed.
